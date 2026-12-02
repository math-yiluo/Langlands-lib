import Langlands.Shimura.PEL.HarrisTaylorCMCompactComponents
import Langlands.Shimura.Unitary.RationalScalarExtension
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # Betti cohomology and arithmetic group cohomology of the Harris CM level -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (U : SmallCMLevel D)

local notation "Gℝ" => HarrisRealGroup n (E →+* ℝ) C.distinguished
local notation "G¹" => HarrisUnitaryGroup n (E →+* ℝ) C.distinguished
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "j" => AlgebraInvolution.unitaryInclusion
  (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished)
local notation "Wℂ" => ℂ ⊗[K] W

section Coefficients

variable [Algebra K ℂ]

omit [Module.Finite ℚ A] in
/-- In the coefficient map the real image of a rational point gives its actual
diagonal point over the coefficient fields. -/
theorem cmHarrisRealCoefficientMap_rational (γ : D.rationalInvolution.similitudes) :
    cmHarrisRealCoefficientMap (K := K) D C (C.rationalMap γ) =
      (D.rationalInvolution.baseChange K).diagonalPoints ℂ
        (D.rationalInvolution.diagonalPoints K γ) := by
  let e := C.realSimilitudesEquiv D.totallyRealBasis
  have h : e.symm (C.rationalMap γ) = D.rationalInvolution.diagonalPoints ℝ γ := by
    rw [← C.realSimilitudesEquiv_diagonal D.totallyRealBasis]
    exact e.symm_apply_apply _
  change (AlgebraInvolution.baseChangeTowerSimilitudes K ℂ D.rationalInvolution).toMonoidHom
    (D.rationalInvolution.pointsMap (Complex.ofRealAm.restrictScalars ℚ) (e.symm (C.rationalMap γ))) = _
  rw [h, AlgebraInvolution.pointsMap_diagonalPoints,
    AlgebraInvolution.baseChangeTowerSimilitudes_toMonoidHom_eq_towerPoints]
  exact D.rationalInvolution.towerPoints_diagonalPoints K ℂ γ

omit [Module.Finite ℚ A] in
/-- The real coefficient action restricts on rational points to the scalar extension of the
action defining the Betti local system. -/
theorem cmHarrisRealCoefficientRep_rational_tmul
    (γ : D.rationalInvolution.similitudes) (z : ℂ) (w : W) :
    cmHarrisRealCoefficientRep D C ρ (C.rationalMap γ) (z ⊗ₜ[K] w) =
      z ⊗ₜ[K] cmHarrisRationalAction D ρ γ w := by
  change ρ.act ℂ (cmHarrisRealCoefficientMap D C (C.rationalMap γ)) (z ⊗ₜ[K] w) = _
  rw [cmHarrisRealCoefficientMap_rational]
  exact congrArg (fun e : Wℂ ≃ₗ[ℂ] Wℂ => e (z ⊗ₜ[K] w))
    (ρ.act_diagonalPoints ℂ (D.rationalInvolution.diagonalPoints K γ))

/-- Restriction of the actual real coefficient representation to the norm-one group. -/
def cmHarrisUnitaryCoefficientRep : Representation ℂ G¹ Wℂ :=
  (cmHarrisRealCoefficientRep D C ρ).comp j

/-- Restriction to the arithmetic subgroup of the component. -/
def cmHarrisComponentCoefficient (t : Gℝ) (g : Gf) :
    Rep ℂ (cmHarrisComponentLattice D C U t g) :=
  Rep.of ((cmHarrisUnitaryCoefficientRep D C ρ).comp (cmHarrisComponentLattice D C U t g).subtype)

/-- Multiplication by the coefficient action of `t⁻¹` transports the rational action to
the norm-one action on the component. -/
theorem cmHarrisUnitaryCoefficientRep_conjugate (t : Gℝ) (g : Gf)
    (γ : cmHarrisRationalComponentGroup D U g) (w : Wℂ) :
    cmHarrisUnitaryCoefficientRep D C ρ (cmHarrisRealComponentMap D C U t g γ)
        (cmHarrisRealCoefficientRep D C ρ t⁻¹ w) =
      cmHarrisRealCoefficientRep D C ρ t⁻¹
        (cmHarrisRealCoefficientRep D C ρ (C.rationalMap γ.val) w) := by
  change cmHarrisRealCoefficientRep D C ρ (j (cmHarrisRealComponentMap D C U t g γ))
      (cmHarrisRealCoefficientRep D C ρ t⁻¹ w) = _
  rw [cmHarrisRealComponentMap_inclusion, ← Module.End.mul_apply, ← map_mul,
    ← Module.End.mul_apply, ← map_mul]
  congr 2
  group

end Coefficients

/-- The complexification of Betti cohomology is the finite product of the arithmetic group
cohomologies of the actual components, with the restricted complex coefficients. -/
def CMHarrisBettiGroupCohomologyStatement : Prop :=
  ∀ [Module.Finite K W] [Algebra K ℂ] (S : CMHarrisCompactComponents D C U) (i : ℕ),
    Nonempty ((ℂ ⊗[K] cmHarrisBettiCohomology D C ρ U i) ≃ₗ[ℂ]
      (∀ a : S.index, groupCohomology
        (cmHarrisComponentCoefficient D C ρ U (S.archimedean a) (S.finiteAdelic a)) i))

/-- A nonzero Betti cohomology group yields a nonzero arithmetic group cohomology group
on at least one of the components. -/
theorem cmHarrisGroupCohomology_nontrivial_of_betti
    (h : CMHarrisBettiGroupCohomologyStatement D C ρ U)
    [Module.Finite K W] [Algebra K ℂ] (S : CMHarrisCompactComponents D C U) (i : ℕ)
    [Nontrivial (cmHarrisBettiCohomology D C ρ U i)] :
    ∃ a : S.index, Nontrivial (groupCohomology
      (cmHarrisComponentCoefficient D C ρ U (S.archimedean a) (S.finiteAdelic a)) i) := by
  obtain ⟨e⟩ := h S i
  let M := cmHarrisBettiCohomology D C ρ U i
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  by_contra! hzero
  exact hxy ((Module.FaithfullyFlat.tensorProduct_mk_injective (A := K) (B := ℂ) M)
    (e.injective (funext fun a => (hzero a).elim _ _)))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
