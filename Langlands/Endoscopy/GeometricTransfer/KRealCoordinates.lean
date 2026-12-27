import Langlands.Endoscopy.GeometricTransfer.KGeometricEvaluation
import Langlands.Endoscopy.GeometricTransfer.KSignCharacter
import Langlands.Endoscopy.LocalDuality.TorusCup
import Langlands.Endoscopy.MW.Triplet

/-! # Real signs for groups of multiplicative type -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open GaloisPointComparison LocalDuality Langlands.Weil.Archimedean

local notation "L" => AlgebraicClosure ℝ
local notation "Γ" => (L ≃ₐ[ℝ] L)

/-- The choice of complex coordinates used in the real Weil projection. -/
def closure : ℂ ≃ₐ[ℝ] L := by
  letI : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩
  exact IsAlgClosure.equiv ℝ ℂ L

def conjugation : Γ := closure.autCongr Complex.conjAe

theorem conjugation_eq : conjugation = MW.realWeilProjection RealWeil.j := rfl

theorem conjugation_mul : conjugation * conjugation = 1 := by
  unfold conjugation
  rw [← map_mul, show Complex.conjAe * Complex.conjAe = 1 by ext z; simp, map_one]

theorem galois_cases (g : Γ) : g = 1 ∨ g = conjugation := by
  obtain ⟨σ, rfl⟩ := closure.autCongr.surjective g
  rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with h | h
  · left
    rw [← map_one closure.autCongr]
    exact congrArg closure.autCongr (AlgEquiv.ext fun z =>
      congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f z) h)
  · right
    exact congrArg closure.autCongr (AlgEquiv.ext fun z =>
      congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f z) h)

private def complexValues {K : Type} [Field K] (e : ℂ ≃* K)
    (M : Type) [CommGroup M] : (M →* Kˣ) ≃* (M →* ℂˣ) where
  toFun f := (Units.map e.symm.toMonoidHom).comp f
  invFun f := (Units.map e.toMonoidHom).comp f
  left_inv f := MonoidHom.ext fun x => Units.ext (e.apply_symm_apply (f x).val)
  right_inv f := MonoidHom.ext fun x => Units.ext (e.symm_apply_apply (f x).val)
  map_mul' f g := MonoidHom.ext fun x => map_mul (Units.map e.symm.toMonoidHom) (f x) (g x)

private theorem closure_bar (z : Lˣ) :
    Units.map closure.symm.toMonoidHom (Units.map conjugation.toMonoidHom z) =
      bar (Units.map closure.symm.toMonoidHom z) := by
  apply Units.ext
  exact closure.symm_apply_apply (Complex.conjAe (closure.symm z.val))

section
variable (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    (e : ℂ ≃* K) (σ : K ≃ₐ[k] K)
    (U : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType U.X.hom] [IsAffineHom U.X.hom] (hU : IsMultiplicativeType U.toGrp)
local notation "A" => (affinePoints U.toGrp (CommAlgCat.of k K))
local notation "M" => (rationalCharacters (baseChanged k K U.toGrp))

private def geometricAction : Multiplicative M →* Multiplicative M :=
  (rationalCharacters.galoisRepresentation k K U.toGrp σ⁻¹).toAddMonoidHom.toMultiplicative

omit [LocallyOfFiniteType U.X.hom] [IsAffineHom U.X.hom] [IsSepClosure k K] in
private theorem geometricAction_apply (x : Multiplicative M) :
    geometricAction k K σ U x =
      ofAdd (rationalCharacters.galoisRepresentation k K U.toGrp σ⁻¹ x.toAdd) := rfl

private def values : A ≃* (Multiplicative M →* ℂˣ) :=
  (evaluationEquiv k K U.toGrp hU).trans (complexValues e _)

private theorem values_apply (a : A) (x : Multiplicative M) :
    values k K e U hU a x =
      Units.map e.symm.toMonoidHom (evaluation k K U.toGrp a x) := rfl

omit [LocallyOfFiniteType U.X.hom] [IsAffineHom U.X.hom] [IsSepClosure k K] in
private theorem geometric_gal (a : A) (x : Multiplicative M) :
    evaluation k K U.toGrp (σ • a) x = Units.map σ.toMonoidHom
      (evaluation k K U.toGrp a (geometricAction k K σ U x)) :=
  (congrArg (evaluation k K U.toGrp (σ • a)) (ofAdd_toAdd x).symm).trans
    ((evaluation_galois k K U.toGrp a σ x.toAdd).trans
      (congrArg (Units.map σ.toMonoidHom)
        (congrArg (evaluation k K U.toGrp a) (geometricAction_apply k K σ U x).symm)))

private theorem values_gal (hσ : ∀ z, Units.map e.symm.toMonoidHom
      (Units.map σ.toMonoidHom z) = bar (Units.map e.symm.toMonoidHom z))
    (a : A) (x : Multiplicative M) :
    values k K e U hU (σ • a) x = bar (values k K e U hU a (geometricAction k K σ U x)) :=
  (values_apply k K e U hU (σ • a) x).trans
    ((congrArg (Units.map e.symm.toMonoidHom) (geometric_gal k K σ U a x)).trans
      ((hσ _).trans (congrArg bar
        (values_apply k K e U hU a (geometricAction k K σ U x)).symm)))

private def makeCoordinates (f : A ≃* (Multiplicative M →* ℂˣ))
    (t : Multiplicative M →* Multiplicative M)
    (h : ∀ a x, f (σ • a) x = bar (f a (t x))) :
    Coordinates σ A (Multiplicative M) where
  eval := f
  τ := t
  gal := h

private def fromEvaluation (hσ : ∀ z, Units.map e.symm.toMonoidHom
      (Units.map σ.toMonoidHom z) = bar (Units.map e.symm.toMonoidHom z)) :
    Coordinates σ (affinePoints U.toGrp (CommAlgCat.of k K))
      (Multiplicative (rationalCharacters (baseChanged k K U.toGrp))) :=
  makeCoordinates k K σ U (values k K e U hU) (geometricAction k K σ U)
    (values_gal k K e σ U hU hσ)
end

variable (T : CommGroupScheme (Spec (CommRingCat.of ℝ)))
  [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
  (hT : IsMultiplicativeType T.toGrp)
local notation "P" => (affinePoints T.toGrp (CommAlgCat.of ℝ L))
local notation "X" => (rationalCharacters (baseChanged ℝ L T.toGrp))

/-- Geometric character coordinates on the points of a real group of multiplicative type. -/
def realCoordinates : Coordinates conjugation P (Multiplicative X) :=
  fromEvaluation ℝ L closure.toMulEquiv conjugation T hT closure_bar

theorem realCoordinates_eval (a : P) (x : Multiplicative X) :
    (realCoordinates T hT).eval a x =
      Units.map closure.symm.toMonoidHom (evaluation ℝ L T.toGrp a x) :=
  values_apply ℝ L closure.toMulEquiv T hT a x

theorem realCoordinates_τ (x : Multiplicative X) :
    (realCoordinates T hT).τ x =
      ofAdd (rationalCharacters.galoisRepresentation ℝ L T.toGrp conjugation⁻¹ x.toAdd) :=
  geometricAction_apply ℝ L conjugation T x

/-- Anti-invariant geometric characters detect all nontrivial real cohomology classes. -/
theorem real_detect (y : TorusH1 ℝ L T) (hy : y ≠ 1) :
    ∃ x : (realCoordinates T hT).anti, (realCoordinates T hT).character x y = -1 :=
  (realCoordinates T hT).detect conjugation_mul galois_cases y hy

end Langlands.Endoscopy.GeometricTransfer.RealPhase
