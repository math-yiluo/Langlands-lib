import Langlands.GroupScheme.BaseChangeReflection
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.GroupScheme.Rational.VectorGroupCoordinates
import Langlands.GroupScheme.Rational.VectorPointLieEquiv
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.Unipotent.PerfectExponentVectorProof
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-! # Coefficient equivariance of vector point-to-tangent comparison -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 140000

namespace Langlands.GroupScheme.RelativeRoot

open GaloisPointComparison

section Coordinates

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
    {V : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom V.X.hom]
    {n : ℕ}
    (e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ V.X) ≃* Multiplicative (Fin n → Γ(T.left, ⊤)))
    (he : IsNaturalVectorCoordinates e)

local instance : IsAffineHom (baseChanged k L V).X.hom := by
  change IsAffineHom (pullback.snd V.X.hom (baseMap k L))
  infer_instance

/-- Vector coordinates over the original field identify points of the
base-changed group with its actual additive Lie group. -/
def baseChangedVectorPointLieEquiv :
    rationalPoints (baseChanged k L V) ≃*
      Multiplicative (Additive (lieKernel (baseChanged k L V) L)) :=
  (baseChangeCoeffEquiv k L V).trans
    ((vectorPointLieEquiv e he (CommAlgCat.of k L)).trans
      (Lie.kernelBaseChangeLinearEquiv k L V L).symm.toAddEquiv).toMultiplicativeRight

/-- The point-to-tangent comparison in descended vector coordinates commutes
with the coefficient automorphisms on actual points and Lie vectors. -/
theorem baseChangedVectorPointLieEquiv_rationalConjugate
    (σ : L ≃ₐ[k] L) (x : rationalPoints (baseChanged k L V)) :
    baseChangedVectorPointLieEquiv k L e he (rationalConjugate k L V σ x) =
      Multiplicative.ofAdd (Lie.baseChangeGaloisEquiv k L V σ
        (Multiplicative.toAdd (baseChangedVectorPointLieEquiv k L e he x))) := by
  let A := CommAlgCat.of k L
  let c := Lie.kernelBaseChangeLinearEquiv k L V L
  change Multiplicative.ofAdd (c.symm (vectorPointLieEquiv e he A
      (Additive.ofMul (baseChangeCoeffEquiv k L V (rationalConjugate k L V σ x))))) =
    Multiplicative.ofAdd (Lie.baseChangeGaloisEquiv k L V σ
      (c.symm (vectorPointLieEquiv e he A (Additive.ofMul (baseChangeCoeffEquiv k L V x)))))
  rw [baseChangeCoeffEquiv_rationalConjugate, Lie.baseChangeGaloisEquiv_apply]
  change _ = Multiplicative.ofAdd (c.symm (lieKernelMapLinear V σ.toAlgHom
    (c (c.symm (vectorPointLieEquiv e he A (Additive.ofMul (baseChangeCoeffEquiv k L V x)))))))
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg (fun z => Multiplicative.ofAdd (c.symm z))
    (vectorPointLieEquiv_naturality e he (CommAlgCat.ofHom σ.toAlgHom) (baseChangeCoeffEquiv k L V x))

end Coordinates

section Exponent

variable (k L : Type u) [Field k] [Field L] [Algebra k L] [IsAlgClosed L]
    (V : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom V.X.hom] [Smooth V.X.hom]

local instance : IsAffineHom (baseChanged k L V).X.hom := by
  change IsAffineHom (pullback.snd V.X.hom (baseMap k L))
  infer_instance

/-- Over an algebraically closed field, the exponent equation on the rational
points of a smooth affine group is the equation of maps on the group itself,
because the group is reduced. -/
private theorem identity_pow_eq_one_of_rationalPoints {K : Type u} [Field K] [IsAlgClosed K]
    (Q : GroupScheme (Spec (CommRingCat.of K))) [Smooth Q.X.hom] [IsAffineHom Q.X.hom]
    (p : ℕ) (hp : ∀ x : rationalPoints Q, x ^ p = 1) :
    (𝟙 Q.X : Q.X ⟶ Q.X) ^ p = 1 := by
  let : IsReduced Q.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ Q.X.hom
  apply hom_ext_rationalPoints
  intro x
  rw [MonObj.comp_pow, Category.comp_id, MonObj.comp_one]
  exact hp x

/-- The exponent equation on the points of the extension to an algebraically
closed field holds for all points of the original group: after extension it is
an equation of maps on the group, and pullback along the field extension is
faithful. -/
private theorem powerEquation_of_baseChange_rationalPoints (p : ℕ)
    (hp : ∀ x : rationalPoints (baseChanged k L V), x ^ p = 1) :
    ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ V.X), x ^ p = 1 := by
  let b := baseMap k L
  have hb := fieldExtension_fpqc k L
  let : Surjective b := hb.1
  let : Flat b := hb.2.1
  let : QuasiCompact b := hb.2.2
  let : Smooth (baseChanged k L V).X.hom := by
    change Smooth (pullback.snd V.X.hom b)
    infer_instance
  let : MonObj ((Over.pullback b).obj V.X) := by
    change MonObj (baseChanged k L V).X
    infer_instance
  have h := identity_pow_eq_one_of_rationalPoints (baseChanged k L V) p hp
  have hV : (𝟙 V.X : V.X ⟶ V.X) ^ p = 1 := by
    apply (Over.pullback b).map_injective
    rw [show (Over.pullback b).map ((𝟙 V.X : V.X ⟶ V.X) ^ p) =
      ((Over.pullback b).map (𝟙 V.X)) ^ p from
        map_pow (Functor.homMonoidHom (Over.pullback b)) _ _,
      (Over.pullback b).map_id V.X, show (Over.pullback b).map (1 : V.X ⟶ V.X) = 1 from
        map_one (Functor.homMonoidHom (Over.pullback b))]
    exact h
  intro T x
  have hx := congrArg (fun m : V.X ⟶ V.X => x ≫ m) hV
  rwa [MonObj.comp_pow, Category.comp_id, MonObj.comp_one] at hx

/-- The exponent equation on geometric points yields a point-to-tangent
equivalence using coordinates over the original perfect field. -/
theorem exists_galoisEquivariantPointLieEquiv_of_residuePower
    [PerfectField k] [IsCommMonObj V.X] [ConnectedSpace V.X.left]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (hp : ∀ x : rationalPoints (baseChanged k L V), x ^ p = 1) :
    ∃ E : rationalPoints (baseChanged k L V) ≃*
        Multiplicative (Additive (lieKernel (baseChanged k L V) L)),
      ∀ (σ : L ≃ₐ[k] L) (x : rationalPoints (baseChanged k L V)),
        E (rationalConjugate k L V σ x) =
          Multiplicative.ofAdd (Lie.baseChangeGaloisEquiv k L V σ (Multiplicative.toAdd (E x))) := by
  obtain ⟨n, he⟩ := perfectFieldExponentVectorGroup k p V inferInstance
    (powerEquation_of_baseChange_rationalPoints k L V p hp)
  obtain ⟨e, hn⟩ := isVectorGroupOfDimension_iff_nonempty_iso.mpr he
  exact ⟨baseChangedVectorPointLieEquiv k L e hn,
    baseChangedVectorPointLieEquiv_rationalConjugate k L e hn⟩

end Exponent

end Langlands.GroupScheme.RelativeRoot
