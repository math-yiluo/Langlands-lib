import Langlands.Global.SimilitudeSecondKindCenter

/-! # Norm and multiplier with the multiplier restricted to the base -/

noncomputable section

open scoped TensorProduct

namespace Langlands.CentralSimple.UnitaryPoints

open Langlands.GroupScheme.SU3Root Langlands.ReducedNorm Langlands.Shimura

universe u

section Restriction

variable {k F B : Type u} [Field k] [Field F] [Algebra k F]
  [Ring B] [Algebra k B] [Algebra F B] [IsScalarTower k F B]
variable (R : Type u) [CommRing R] [Algebra k R]

local notation "S" => F ⊗[k] R

private theorem tensorEquiv_involution (σ : AlgebraInvolution k B) (τ : AlgebraInvolution F B)
    (h : ∀ a : B, σ a = τ a) (a : R ⊗[k] B) :
    tensorEquiv k F B R (σ.baseChange R a) = τ.baseChange S (tensorEquiv k F B R a) := by
  induction a using TensorProduct.inductionOn with
  | tmul r a => simp only [AlgebraInvolution.baseChange_tmul, tensorEquiv_tmul, h]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- View a similitude over `R` as a similitude over `F ⊗[k] R`, with scalar-extended
multiplier. -/
def restrictScalarsSimilitudeMap (σ : AlgebraInvolution k B) (τ : AlgebraInvolution F B)
    (h : ∀ a : B, σ a = τ a) :
    (σ.baseChange R).similitudes →* (τ.baseChange S).similitudes :=
  (σ.baseChange R).map (τ.baseChange S) (tensorEquiv k F B R).toRingHom
    (Algebra.TensorProduct.includeRight : R →ₐ[k] S).toRingHom
    (tensorEquiv_involution R σ τ h) (fun r => tensorEquiv_tmul k F B R r 1)

private theorem scalarCoefficientUnit_injective :
    Function.Injective (scalarCoefficientUnit k F R) :=
  Units.map_injective (Algebra.TensorProduct.includeRight_injective (algebraMap k F).injective)

theorem restrictScalarsSimilitudeMap_injective (σ : AlgebraInvolution k B)
    (τ : AlgebraInvolution F B) (h : ∀ a : B, σ a = τ a) :
    Function.Injective (restrictScalarsSimilitudeMap R σ τ h) := by
  intro x y hxy
  apply Subtype.ext
  exact Prod.ext
    (Units.map_injective (tensorEquiv k F B R).injective (congrArg (fun g => g.1.1) hxy))
    (scalarCoefficientUnit_injective R (congrArg (fun g => g.1.2) hxy))

end Restriction

section Target

variable (k F E : Type u) [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
variable (R : Type u) [CommRing R] [Algebra k R]

local notation "S" => F ⊗[k] R

/-- The norm-multiplier target with multiplier in `Rˣ`, given by pulling back the
target over `F ⊗[k] R` along the scalar inclusion on the multiplier. -/
def restrictedNormMultiplierTarget (n : ℕ) : Subgroup ((E ⊗[F] S)ˣ × Rˣ) :=
  (normMultiplierTarget F E S n).comap
    ((MonoidHom.fst _ _).prod ((scalarCoefficientUnit k F R).comp (MonoidHom.snd _ _)))

theorem mem_restrictedNormMultiplierTarget (n : ℕ) (p : (E ⊗[F] S)ˣ × Rˣ) :
    p ∈ restrictedNormMultiplierTarget k F E R n ↔
      p.1 * conjugateCoefficientUnit F E S p.1 =
        scalarCoefficientUnit F E S (scalarCoefficientUnit k F R p.2) ^ n := Iff.rfl

end Target

section Similitudes

variable {k F E B : Type u} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Ring B] [Algebra k B] [Algebra F B] [Algebra E B] [IsScalarTower k F B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
variable (R : Type u) [CommRing R] [Algebra k R]
variable (σ : AlgebraInvolution k B) (τ : AlgebraInvolution F B)
  (h : ∀ a : B, σ a = τ a)
  (hτ : ∀ a : E, τ (algebraMap E B a) = algebraMap E B (conjugation F E a))

local notation "S" => F ⊗[k] R

/-- The relative reduced norm together with the original multiplier of a similitude
over `R`. -/
def restrictedNormMultiplierMap :
    (σ.baseChange R).similitudes →* restrictedNormMultiplierTarget k F E R (reducedDegree E B) :=
  let e := (MonoidHom.fst _ _).comp (normMultiplierTarget F E S (reducedDegree E B)).subtype
  let f := (normMultiplierMap τ hτ S).comp (restrictScalarsSimilitudeMap R σ τ h)
  ((e.comp f).prod (σ.baseChange R).multiplier).codRestrict _ (fun g => by
    change (f g).1 ∈ normMultiplierTarget F E S (reducedDegree E B)
    exact (f g).2)

theorem mem_restrictedNormMultiplierMap_ker_iff (g : (σ.baseChange R).similitudes) :
    g ∈ (restrictedNormMultiplierMap R σ τ h hτ).ker ↔
      restrictScalarsSimilitudeMap R σ τ h g ∈ (normMultiplierMap τ hτ S).ker := by
  rw [mem_normMultiplierMap_ker_iff, MonoidHom.mem_ker, Subtype.ext_iff]
  let x := relativeNorm F E B S (restrictScalarsSimilitudeMap R σ τ h g).1.1
  change (x, g.1.2) = (1, 1) ↔ x = 1 ∧ scalarCoefficientUnit k F R g.1.2 = 1
  simp only [Prod.mk.injEq, ← map_one (scalarCoefficientUnit k F R),
    (scalarCoefficientUnit_injective R).eq_iff]

/-- The kernel for the base multiplier is the special unitary group on `F ⊗[k] R`. -/
def specialUnitaryEquivRestrictedNormMultiplierKernel :
    specialUnitaryPoints E (asFirstKind τ) S ≃* (restrictedNormMultiplierMap R σ τ h hτ).ker := by
  let ρ := restrictScalarsSimilitudeMap R σ τ h
  let K := (restrictedNormMultiplierMap R σ τ h hτ).ker
  let K' := (normMultiplierMap τ hτ S).ker
  let f : K →* K' := (ρ.comp K.subtype).codRestrict K' (fun g =>
    (mem_restrictedNormMultiplierMap_ker_iff R σ τ h hτ g.1).mp g.2)
  have hf : Function.Injective f := fun _ _ he =>
    Subtype.ext (restrictScalarsSimilitudeMap_injective R σ τ h (congrArg Subtype.val he))
  have hs : Function.Surjective f := by
    intro y
    have hy := (mem_normMultiplierMap_ker_iff τ hτ S y.1).mp y.2
    let e := tensorEquiv k F B R
    let z := Units.map e.symm.toMonoidHom y.1.1.1
    have hz : e (z : R ⊗[k] B) = y.1.1.1 := e.apply_symm_apply _
    let x : (σ.baseChange R).similitudes := ⟨(z, 1), by
      rw [AlgebraInvolution.mem_similitudes_iff]
      change (z : R ⊗[k] B) * σ.baseChange R z = 1
      apply e.injective
      rw [map_mul, show e (σ.baseChange R z) = τ.baseChange S (e z) from
        tensorEquiv_involution R σ τ h z, hz, map_one]
      have hu := ((τ.baseChange S).mem_similitudes_iff y.1.1).mp y.1.2
      simpa only [hy.2, Units.val_one, map_one] using hu⟩
    have hxy : ρ x = y.1 := by
      apply Subtype.ext
      apply Prod.ext
      · exact Units.ext hz
      · change scalarCoefficientUnit k F R 1 = y.1.1.2
        rw [map_one, hy.2]
    have hx : x ∈ K := (mem_restrictedNormMultiplierMap_ker_iff R σ τ h hτ x).mpr
      (hxy ▸ y.2)
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact (specialUnitaryEquivNormMultiplierKernel τ hτ S).trans (MulEquiv.ofBijective f ⟨hf, hs⟩).symm

end Similitudes

end Langlands.CentralSimple.UnitaryPoints

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints

private theorem scalarTowerRat (F B : Type) [CommRing F] [Ring B]
    [Algebra ℚ F] [Algebra F B] [Algebra ℚ B] : IsScalarTower ℚ F B :=
  IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

private theorem scalarTowerComp (F E B : Type) [CommRing F] [CommRing E] [Ring B]
    [Algebra F E] [Algebra E B] :
    letI : Algebra F B := Algebra.compHom B (algebraMap F E)
    IsScalarTower F E B := by
  let _ : Algebra F B := Algebra.compHom B (algebraMap F E)
  exact IsScalarTower.of_algebraMap_eq' rfl

variable {B : Type} [Ring B] [Algebra ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
variable (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)
variable (R : Type) [CommRing R] [Algebra ℚ R]

/-- The common coefficient target of the norm and rational multiplier for a
second-kind involution and its hermitian twists. -/
def rationalNormMultiplierTarget :=
  letI := σ.isQuadraticExtension_rationalFixedCenter hσ
  restrictedNormMultiplierTarget ℚ σ.rationalFixedCenter (RationalCenter B) R
    (reducedDegree (RationalCenter B) B)

/-- The norm and multiplier map on the rational similitude group's `R`-points. -/
def rationalNormMultiplierMap :
    (σ.baseChange R).similitudes →* σ.rationalNormMultiplierTarget hσ R := by
  letI := σ.isQuadraticExtension_rationalFixedCenter hσ
  letI : Algebra σ.rationalFixedCenter B := σ.rationalFixedCenterAlgebra
  letI := scalarTowerRat σ.rationalFixedCenter B
  letI := scalarTowerComp σ.rationalFixedCenter (RationalCenter B) B
  exact restrictedNormMultiplierMap (E := RationalCenter B) R σ σ.overRationalFixedCenter
    (fun _ => rfl) (σ.apply_center_eq_conjugation hσ)

/-- The norm and multiplier of a twisted similitude lie in the same coefficient target. -/
def rationalTwistNormMultiplierMap (h : Bˣ) (hh : σ (h : B) = h) :
    ((σ.hermitianTwist h hh).baseChange R).similitudes →*
      σ.rationalNormMultiplierTarget hσ R := by
  letI := σ.isQuadraticExtension_rationalFixedCenter hσ
  letI : Algebra σ.rationalFixedCenter B := σ.rationalFixedCenterAlgebra
  letI := scalarTowerRat σ.rationalFixedCenter B
  letI := scalarTowerComp σ.rationalFixedCenter (RationalCenter B) B
  exact restrictedNormMultiplierMap (E := RationalCenter B) R (σ.hermitianTwist h hh)
    (σ.overRationalFixedCenter.adjoint h hh) (fun _ => rfl)
    (adjoint_apply_center _ _ _ (σ.apply_center_eq_conjugation hσ))

end Langlands.Shimura.AlgebraInvolution
