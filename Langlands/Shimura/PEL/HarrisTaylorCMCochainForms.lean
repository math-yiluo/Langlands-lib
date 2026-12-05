import Langlands.Shimura.PEL.HarrisTaylorCMDeRhamNaturality
import Langlands.Shimura.PEL.HarrisTaylorCMSliceRestriction
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientUnitaryDifferential
import Langlands.Shimura.Unitary.HarrisUnitarySmoothCohomologyComparison
import Langlands.Representation.Archimedean.RelativeCohomologyLocalRetraction
import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors
import Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInjectivity

/-! # Global equivariant forms of relative cochains on the Harris CM ball cover -/

noncomputable section

open Set
open scoped ContDiff TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Analysis

section Generic

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "V" => (Fin r → ℂ)
local notation "L" => HarrisUnitaryLieAlgebra (r + 1) I
local notation "Ub" => harrisNegativeBallSet r
local notation "P" => harrisUnitaryStabilizerPair (r + 1) I d

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable (Δ : Subgroup (HarrisUnitaryGroup (r + 1) I d))
  (ρ : Representation ℂ (HarrisUnitaryGroup (r + 1) I d) W) (e : W ≃ₗ[ℂ] F)
variable {ξ : HarrisUnitaryLieAlgebra (r + 1) I →ₗ⁅ℂ⁆ Module.End ℂ W} [Module.Finite ℂ W]
  (hξ : IsHarrisUnitaryDifferential ρ ξ)

local notation "Q" => harrisUnitarySmoothQuotient (r + 1) I d Δ
local notation "ρK" => Representation.tprod (harrisUnitarySmoothCompactAction (r + 1) I d Δ)
  (MonoidHom.comp ρ (Subgroup.subtype (harrisUnitaryCompact (r + 1) I d)))
local notation "πQ" => lieTensorRepresentation (harrisUnitarySmoothLieAction Δ) ξ

/-- On the ball, the exterior derivative of the form of a relative cochain `c` is the form of a
relative cochain `c'` whose values are the Chevalley–Eilenberg differential of `c`. -/
theorem extDeriv_harrisCochainForm {q : ℕ} {c : L [⋀^Fin q]→ₗ[ℂ] (Q ⊗[ℂ] W)}
    {c' : L [⋀^Fin (q + 1)]→ₗ[ℂ] (Q ⊗[ℂ] W)}
    (hc : c ∈ HarishChandraPair.cochains P ρK πQ q)
    (hc' : c' ∈ HarishChandraPair.cochains P ρK πQ (q + 1))
    (hd : chevalleyEilenbergDifferential πQ q c = ⇑c') {z : V} (hz : z ∈ Ub) :
    extDeriv (harrisCochainForm e hξ c) z = harrisCochainForm e hξ c' z := by
  have hCE := chevalleyEilenbergDifferential_harrisInvariantsCochain Δ ρ e hξ
    (harrisCochainInvariant Δ ρ e hξ (c := c) hc)
  rw [harrisInvariantsCochain_eq_of_val_eq Δ ρ e hξ hc _ rfl, hd] at hCE
  have h := harrisInvariantsCochain_injective Δ ρ e hξ (q + 1)
    ((DFunLike.coe_injective hCE).symm.trans
      (harrisInvariantsCochain_eq_of_val_eq Δ ρ e hξ hc'
        (harrisCochainInvariant Δ ρ e hξ (c := c') hc') rfl).symm)
  have h2 : formDerivative (U := Ub) (harrisCochainForm e hξ c) z =
      harrisCochainForm e hξ c' z := congrArg (fun β => β.val.val z) h
  rwa [formDerivative, indicator_of_mem hz] at h2

end Generic

section RelativeComplexMap

open _root_.CategoryTheory HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Kg : Type} [Group Kg] {Lg : Type} [LieRing Lg] [LieAlgebra ℂ Lg]
  (P : HarishChandraPair Kg Lg) {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ Kg V} {π : Lg →ₗ⁅ℂ⁆ Module.End ℂ V}
  (X : CochainComplex (ModuleCat.{0} ℂ) ℕ) (s : ∀ q, P.cochains ρ π q →ₗ[ℂ] X.X q)
  (hs : ∀ q (c : P.cochains ρ π q) (c' : P.cochains ρ π (q + 1)),
    chevalleyEilenbergDifferential π q c.1 = ⇑c'.1 → (X.d q (q + 1)).hom (s q c) = s (q + 1) c')

/-- The restriction to cocycles of a family of linear maps from relative cochains to a complex
of modules. -/
def relativeCocycleHom (q : ℕ) : ModuleCat.of ℂ (P.cocycles ρ π q) ⟶ X.X q :=
  ModuleCat.ofHom ((s q).comp (Submodule.inclusion inf_le_left))

include hs in
theorem relativeCocycleHom_d (q : ℕ) : relativeCocycleHom P X s q ≫ X.d q (q + 1) = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun u => ?_)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  refine (hs q ⟨u.1, u.2.1⟩ 0 ?_).trans (map_zero _)
  rw [LinearMap.mem_ker.mp u.2.2]
  rfl

/-- The map from relative cocycles to the homology of `X`, for a family of maps commuting with
the differentials. -/
def relativeCocycleHomology (q : ℕ) : ModuleCat.of ℂ (P.cocycles ρ π q) ⟶ X.homology q :=
  X.liftCycles (relativeCocycleHom P X s q) (q + 1) (by simp) (relativeCocycleHom_d P X s hs q) ≫
    X.homologyπ q

theorem relativeCocycleHomology_coboundary (q : ℕ) :
    P.coboundaries ρ π q ≤ LinearMap.ker (relativeCocycleHomology P X s hs q).hom := by
  cases q with
  | zero =>
    intro u hu
    change u ∈ (⊥ : Submodule ℂ (P.cocycles ρ π 0)) at hu
    rw [Submodule.mem_bot] at hu
    rw [hu]
    exact Submodule.zero_mem _
  | succ n =>
    intro u hu
    obtain ⟨h, hh, hu⟩ := hu
    rw [LinearMap.mem_ker]
    have hcyc : (X.liftCycles (relativeCocycleHom P X s (n + 1)) (n + 1 + 1) (by simp)
        (relativeCocycleHom_d P X s hs (n + 1))).hom u =
        (X.toCycles n (n + 1)).hom (s n ⟨h, hh⟩) := by
      apply (ModuleCat.mono_iff_injective (X.iCycles (n + 1))).mp inferInstance
      change (X.liftCycles (relativeCocycleHom P X s (n + 1)) (n + 1 + 1) (by simp)
          (relativeCocycleHom_d P X s hs (n + 1)) ≫ X.iCycles (n + 1)).hom u =
        (X.toCycles n (n + 1) ≫ X.iCycles (n + 1)).hom _
      rw [HomologicalComplex.liftCycles_i, HomologicalComplex.toCycles_i,
        hs n ⟨h, hh⟩ ⟨u.1, u.2.1⟩ hu]
      rfl
    rw [relativeCocycleHomology, ModuleCat.hom_comp, LinearMap.comp_apply, hcyc,
      ← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.toCycles_comp_homologyπ,
      ModuleCat.hom_zero, LinearMap.zero_apply]

/-- The map on relative cohomology induced by a family of linear maps from relative cochains to
a complex of modules that commutes with the differentials. -/
def relativeCohomologyToHomology (q : ℕ) : P.cohomology ρ π q →ₗ[ℂ] X.homology q :=
  (P.coboundaries ρ π q).liftQ (relativeCocycleHomology P X s hs q).hom
    (relativeCocycleHomology_coboundary P X s hs q)

theorem relativeCohomologyToHomology_mk (q : ℕ) (u : P.cocycles ρ π q) :
    relativeCohomologyToHomology P X s hs q (Submodule.Quotient.mk u) =
      (relativeCocycleHomology P X s hs q).hom u :=
  rfl

omit hs in
/-- An element of a complex of modules whose class in homology vanishes is, up to an epimorphism
from a module onto `ℂ`, a boundary: the element form of the refinement criterion. -/
private theorem exists_d_eq_of_liftCycles_homologyπ (i q : ℕ) (hi : (ComplexShape.up ℕ).prev q = i)
    (v : X.X q) (hv : (X.d q (q + 1)).hom v = 0)
    (h0 : X.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ v)) (q + 1) (by simp)
      (ModuleCat.hom_ext (LinearMap.ext_ring (by
        rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
          LinearMap.toSpanSingleton_apply, one_smul, hv, ModuleCat.hom_zero,
          LinearMap.zero_apply]))) ≫ X.homologyπ q = 0) :
    ∃ b : X.X i, (X.d i q).hom b = v := by
  obtain ⟨A', π', hπ, x₁, hx⟩ :=
    (X.liftCycles_comp_homologyπ_eq_zero_iff_up_to_refinements i q (q + 1) hi (by simp) _ _).mp h0
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective π').mp hπ (1 : ℂ)
  refine ⟨x₁.hom a, ?_⟩
  have h := congrArg (fun φ => φ.hom a) hx
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ha, ModuleCat.hom_ofHom,
    LinearMap.toSpanSingleton_apply, one_smul] at h
  exact h.symm

/-- If the class of a cocycle of degree `n + 1` vanishes in the homology of `X`, its image is a
boundary. -/
theorem exists_d_eq_of_relativeCocycleHomology_eq_zero (n : ℕ) (u : P.cocycles ρ π (n + 1))
    (hu : (relativeCocycleHomology P X s hs (n + 1)).hom u = 0) :
    ∃ b : X.X n, (X.d n (n + 1)).hom b = s (n + 1) ⟨u.1, u.2.1⟩ := by
  refine exists_d_eq_of_liftCycles_homologyπ X n (n + 1) (by simp) _ ?_ ?_
  · exact congrArg (fun φ => φ.hom u) (relativeCocycleHom_d P X s hs (n + 1))
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    refine Eq.trans ?_ (hu.trans rfl)
    simp only [relativeCocycleHomology, ModuleCat.hom_comp, LinearMap.comp_apply]
    congr 1
    apply (ModuleCat.mono_iff_injective (X.iCycles (n + 1))).mp inferInstance
    change (X.liftCycles _ _ _ _ ≫ X.iCycles (n + 1)).hom 1 =
      (X.liftCycles (relativeCocycleHom P X s (n + 1)) (n + 1 + 1) (by simp)
        (relativeCocycleHom_d P X s hs (n + 1)) ≫ X.iCycles (n + 1)).hom u
    simp only [HomologicalComplex.liftCycles_i, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply, one_smul]
    rfl

/-- If the class of a cocycle of degree `0` vanishes in the homology of `X`, its image is `0`. -/
theorem eq_zero_of_relativeCocycleHomology_eq_zero (u : P.cocycles ρ π 0)
    (hu : (relativeCocycleHomology P X s hs 0).hom u = 0) : s 0 ⟨u.1, u.2.1⟩ = 0 := by
  obtain ⟨b, hb⟩ := exists_d_eq_of_liftCycles_homologyπ X 0 0 (by simp) (s 0 ⟨u.1, u.2.1⟩)
    (congrArg (fun φ => φ.hom u) (relativeCocycleHom_d P X s hs 0)) (by
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      refine Eq.trans ?_ (hu.trans rfl)
      simp only [relativeCocycleHomology, ModuleCat.hom_comp, LinearMap.comp_apply]
      congr 1
      apply (ModuleCat.mono_iff_injective (X.iCycles 0)).mp inferInstance
      change (X.liftCycles _ _ _ _ ≫ X.iCycles 0).hom 1 =
        (X.liftCycles (relativeCocycleHom P X s 0) (0 + 1) (by simp)
          (relativeCocycleHom_d P X s hs 0) ≫ X.iCycles 0).hom u
      simp only [HomologicalComplex.liftCycles_i, ModuleCat.hom_ofHom,
        LinearMap.toSpanSingleton_apply, one_smul]
      rfl)
  rw [← hb, X.shape 0 0 (by simp), ModuleCat.hom_zero, LinearMap.zero_apply]

end RelativeComplexMap

namespace PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal Langlands.QuotientIntegration
open Langlands.Archimedean.HarishChandraPair NumberField _root_.Algebra
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing

local instance cmHarrisCochainNestedAddCommGroup {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) (T : Submodule ℂ S) : AddCommGroup T :=
  Submodule.addCommGroup T

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  (χ : positiveRealScalars →* ℂˣ) (U : SmallCMLevel D)
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup (r + 1) I d
local notation "G¹" => HarrisUnitaryGroup (r + 1) I d
local notation "σ" => D.rationalInvolution
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "j" => (harrisArchimedeanInvolution (r + 1) I d).unitaryInclusion
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "Aχ" => D.automorphicCharacterForms C z χ
local notation "Forms" => fixedVectors (R := ℂ) (V := D.automorphicCharacterForms C z χ)
  (D.automorphicCharacterFiniteAction C z χ) Kf
local notation "Q" => harrisUnitaryStabilizerPair (r + 1) I d
local notation "ιQ" => D.actualUnitaryPairInclusion C
local notation "Kc" => harrisUnitaryCompact (r + 1) I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra (r + 1) I
local notation "Wℂ" => ℂ ⊗[K] W
local notation "Wχ" => D.coefficientCharacterVectors C z χ⁻¹ ρ
local notation "ρQ" => cmHarrisLevelUnitaryKAction D C χ (U := U)
local notation "πQ" => cmHarrisLevelUnitaryLieAction D C χ (U := U)
local notation "ρW" => (D.coefficientCharacterKAction C z χ⁻¹
  (D.positiveRealScalarStabilizer_commute C) ρ).comp (ιQ).groupHom
local notation "πW" => (D.coefficientCharacterLieAction C z χ⁻¹
  (D.positiveRealScalarStabilizer_ad C) ρ).comp (ιQ).lieHom
local notation "ρc" => cmHarrisUnitaryCoefficientRep D C ρ
local notation "ξc" => cmHarrisUnitaryCoefficientLie D C ρ
local notation "Vc" => (CoefficientIndex K W → ℂ)

local instance cmHarrisCochainFintypeEmb : Fintype I := Fintype.ofFinite I

local instance cmHarrisCochainCharacterFormsAddCommGroup : AddCommGroup Aχ :=
  Submodule.addCommGroup _

local instance cmHarrisCochainFormsAddCommGroup : AddCommGroup Forms :=
  Submodule.addCommGroup _

/-! ## Coefficients -/

variable (K W) in
/-- Coordinates of `ℂ ⊗_K W` in the chosen basis of `W`. -/
def cmHarrisCoefficientCoordinates : Wℂ ≃ₗ[ℂ] Vc :=
  (Algebra.TensorProduct.basis ℂ (coefficientBasis K W)).equivFun

omit [NumberField K] in
theorem cmHarrisCoefficientCoordinates_tmul (a : ℂ) (w : W) :
    cmHarrisCoefficientCoordinates K W (a ⊗ₜ w) = a • coefficientInclusion w := by
  funext t
  simp only [cmHarrisCoefficientCoordinates, Module.Basis.equivFun_apply,
    Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply,
    Pi.smul_apply, coefficientInclusion_apply]

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- In coordinates, the real coefficient action of a rational point is the matrix action
`cmHarrisComplexCoefficientAction`. -/
theorem cmHarrisCoefficientCoordinates_rational (γ : (σ).similitudes) (u : Wℂ) :
    cmHarrisCoefficientCoordinates K W (cmHarrisRealCoefficientRep D C ρ (C.rationalMap γ) u) =
      cmHarrisComplexCoefficientAction D ρ γ (cmHarrisCoefficientCoordinates K W u) := by
  induction u using TensorProduct.inductionOn with
  | tmul a w =>
    rw [cmHarrisRealCoefficientRep_rational_tmul, cmHarrisCoefficientCoordinates_tmul,
      cmHarrisCoefficientCoordinates_tmul, map_smul, cmHarrisComplexCoefficientAction_inclusion]
  | add u u' hu hu' => simp only [map_add, hu, hu']

/-- The inclusion of the coefficient vectors of central character `χ⁻¹` into `ℂ ⊗_K W`, as a
map of modules over the norm-one pair. -/
def cmHarrisCharacterCoefficientInclusion :
    coefficientIntertwiners ρW πW ((ρc).comp (Kc).subtype) ξc :=
  ⟨(Wχ).subtype, mem_coefficientIntertwiners.mpr
    ⟨fun k w => (coefficientKRepresentation_actualUnitaryPairInclusion D C ρ k ▸ rfl :
        D.coefficientKRepresentation C ρ ((ιQ).groupHom k) w.1 = ρc k.1 w.1),
      fun _ _ => rfl⟩⟩

/-! ## Slices -/

local notation "Δ(" g ")" => cmHarrisComponentLattice D C U 1 g

/-- Restriction of fixed-level forms to the slice `x ↦ f(x, g)`, as a map of modules over the
norm-one pair. -/
def cmHarrisSliceIntertwiner (g : Gf) :
    coefficientIntertwiners ρQ πQ (harrisUnitarySmoothCompactAction (r + 1) I d (Δ(g)))
      (harrisUnitarySmoothLieAction (Δ(g))) :=
  ⟨cmHarrisSliceRestriction D C χ 1 g, mem_coefficientIntertwiners.mpr
    ⟨fun k f => cmHarrisSliceRestriction_compact D C χ 1 g k f,
      fun X f => cmHarrisSliceRestriction_lie D C χ 1 g X f⟩⟩

/-- The slice restriction tensored with the inclusion of coefficients. -/
abbrev cmHarrisSliceTensor (g : Gf) :=
  tensorMapCoefficientIntertwiners (cmHarrisSliceIntertwiner D C χ U g)
    (cmHarrisCharacterCoefficientInclusion D C χ ρ)

/-! ## Evaluation at points of the cover -/

/-- Evaluation of the slice at `g` of a tensor of a form and a coefficient vector at the
norm-one point `h`: `f ⊗ w ↦ f(h, g) ρ(h) w` (`cmHarrisFormEval_tmul`). -/
def cmHarrisFormEval (h : G¹) (g : Gf) : Forms ⊗[ℂ] Wχ →ₗ[ℂ] Wℂ :=
  LinearMap.proj h ∘ₗ (harrisUnitarySmoothInduced (Δ(g)) ρc).subtype ∘ₗ
    harrisUnitaryTensorToInduced (isHarrisUnitaryDifferential_cmHarrisUnitaryCoefficientLie D C ρ) ∘ₗ
    (cmHarrisSliceTensor D C χ U ρ g).1

omit [IsScalarTower ℚ F A] in
theorem cmHarrisFormEval_tmul (h : G¹) (g : Gf) (f : Forms) (w : Wχ) :
    cmHarrisFormEval D C χ U ρ h g (f ⊗ₜ w) =
      f.1.1.1 (cmHarrisRealPoint D C (1 * j h), g) • ρc h w.1 := by
  change (harrisUnitaryTensorToInduced
    (isHarrisUnitaryDifferential_cmHarrisUnitaryCoefficientLie D C ρ)
      (cmHarrisSliceRestriction D C χ 1 g f ⊗ₜ w.1)).val h = _
  rw [harrisUnitaryTensorToInduced_tmul]
  rfl

omit [IsScalarTower ℚ F A] in
/-- Evaluation is invariant under right translation of the finite-adelic point by the level. -/
theorem cmHarrisFormEval_mul_level (h : G¹) (g : Gf) (k : Kf) :
    cmHarrisFormEval D C χ U ρ h (g * k.1) = cmHarrisFormEval D C χ U ρ h g := by
  refine TensorProduct.ext' fun f w => ?_
  rw [cmHarrisFormEval_tmul, cmHarrisFormEval_tmul]
  congr 1
  exact cmHarrisFixedForm_finite_mul D C χ f k (cmHarrisRealPoint D C (1 * j h), g)

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- The real point of a rational similitude is its diagonal image. -/
theorem cmHarrisRealPoint_rational (γ : (σ).similitudes) :
    cmHarrisRealPoint D C (C.rationalMap γ) = (σ).diagonalPoints ℝ γ := by
  rw [← C.realSimilitudesEquiv_diagonal D.totallyRealBasis]
  exact (C.realSimilitudesEquiv D.totallyRealBasis).symm_apply_apply _

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- The real point of a split real scalar is the scalar point. -/
theorem cmHarrisRealPoint_splitScalar (s : ℝˣ) :
    cmHarrisRealPoint D C (harrisSplitCentralScalar (r + 1) I d s) = scalarPoint σ s := by
  apply (C.realSimilitudesEquiv D.totallyRealBasis).injective
  change C.realSimilitudesEquiv D.totallyRealBasis
    ((C.realSimilitudesEquiv D.totallyRealBasis).symm _) = _
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact ((D.realMatrixEquiv C).commutes (s : ℝ)).symm
  · rfl

/-- The positive square root `√|ν(a)|` of the absolute multiplier, as a positive real scalar. -/
def cmHarrisRootScalar (a : Gℝ) : positiveRealScalars :=
  ⟨harrisAbsMultiplierRoot (r + 1) I d a, by
    change 0 < Real.sqrt |((AlgebraInvolution.multiplier
      (harrisArchimedeanInvolution (r + 1) I d) a : ℝˣ) : ℝ)|
    exact Real.sqrt_pos.2 (abs_pos.2 (Units.ne_zero _))⟩

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] [Module.Finite K W] in
/-- A split positive real scalar acts on the coefficient vectors of character `χ⁻¹` by
`χ⁻¹`. -/
theorem cmHarrisRealCoefficientRep_splitScalar (s : positiveRealScalars) (w : Wχ) :
    cmHarrisRealCoefficientRep D C ρ (harrisSplitCentralScalar (r + 1) I d s.1) w.1 =
      ((χ⁻¹ s : ℂˣ) : ℂ) • w.1 := by
  rw [← coefficientRepresentation_cmHarrisRealPoint, cmHarrisRealPoint_splitScalar]
  exact w.2 s

variable (hpos : ∀ a : HarrisRealGroup (r + 1) (E →+* ℝ) C.distinguished,
  0 < (AlgebraInvolution.multiplier
    (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished) a : ℝˣ).val)

omit [IsScalarTower ℚ F A] in
/-- **Transformation law of evaluation.** For a rational similitude `γ` with norm-one
normalization `n` of its real image and `k` in the level,
`Eval(n h, γ g k⁻¹) = ρ(γ) Eval(h, g)`: the rational invariance of forms, the central character
`χ` of forms and the central character `χ⁻¹` of the coefficients cancel the scalar
normalization. -/
theorem cmHarrisFormEval_rational (γ : (σ).similitudes) (h : G¹) (g : Gf) (k : Kf)
    (u : Forms ⊗[ℂ] Wχ) :
    cmHarrisFormEval D C χ U ρ (harrisNormOne hpos (C.rationalMap γ) * h)
        ((σ).finiteAdelicDiagonal γ * g * (k.1)⁻¹) u =
      cmHarrisRealCoefficientRep D C ρ (C.rationalMap γ) (cmHarrisFormEval D C χ U ρ h g u) := by
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [map_add, hu, hu']
  | tmul f w =>
    set a := C.rationalMap γ with ha
    set s := cmHarrisRootScalar D C a with hs
    have hsc : (s⁻¹).1 = (harrisAbsMultiplierRoot (r + 1) I d a)⁻¹ := rfl
    have hj : 1 * j (harrisNormOne hpos a * h) =
        a * j h * harrisSplitCentralScalar (r + 1) I d (s⁻¹).1 := by
      rw [one_mul, _root_.map_mul, harrisNormOne_inclusion, hsc, _root_.map_inv, mul_assoc,
        (harrisSplitCentralScalar_commute (r + 1) I d _ (j h)).inv_left.eq, ← mul_assoc]
    let P := cmHarrisRealPoint D C (j h)
    have hf : f.1.1.1 (cmHarrisRealPoint D C (1 * j (harrisNormOne hpos a * h)),
        (σ).finiteAdelicDiagonal γ * g * (k.1)⁻¹) =
        ((χ s⁻¹ : ℂˣ) : ℂ) * f.1.1.1 (cmHarrisRealPoint D C (1 * j h), g) := by
      rw [hj, cmHarrisRealPoint_mul, cmHarrisRealPoint_mul, ha, cmHarrisRealPoint_rational,
        cmHarrisRealPoint_splitScalar, one_mul]
      calc f.1.1.1 ((σ).diagonalPoints ℝ γ * P * scalarPoint σ (s⁻¹).1,
            (σ).finiteAdelicDiagonal γ * g * (k.1)⁻¹)
          = f.1.1.1 ((σ).diagonalPoints ℝ γ * P * scalarPoint σ (s⁻¹).1,
            (σ).finiteAdelicDiagonal γ * g) :=
            cmHarrisFixedForm_finite_mul D C χ f k⁻¹ (_, _)
        _ = f.1.1.1 (D.rationalDiagonal γ * (P * scalarPoint σ (s⁻¹).1, g)) := by
            apply congrArg f.1.1.1
            exact Prod.ext (mul_assoc _ _ _) rfl
        _ = f.1.1.1 (P * scalarPoint σ (s⁻¹).1, g) := cmHarrisForm_rational_mul D C χ f.1 γ _
        _ = _ := D.automorphicPositiveRealScalar_apply C χ f.1 s⁻¹ (P, g)
    have hw : ρc (harrisNormOne hpos a * h) w.1 =
        cmHarrisRealCoefficientRep D C ρ a (ρc h (((χ⁻¹ s⁻¹ : ℂˣ) : ℂ) • w.1)) := by
      change cmHarrisRealCoefficientRep D C ρ (j (harrisNormOne hpos a * h)) w.1 = _
      rw [← one_mul (j (harrisNormOne hpos a * h)), hj, _root_.map_mul, _root_.map_mul,
        Module.End.mul_apply, Module.End.mul_apply, cmHarrisRealCoefficientRep_splitScalar]
      rfl
    rw [cmHarrisFormEval_tmul, cmHarrisFormEval_tmul, hf, hw, map_smul, map_smul, map_smul,
      smul_smul]
    congr 1
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ (Units.ne_zero _), one_mul]

/-! ## The global form of a relative cochain -/

local notation "Ball" => harrisNegativeBallSet r
local notation "ιL" => harrisUnitaryLieModelInclusion (r + 1) I d
local notation "o" => harrisBallOrigin r
local notation "Mx" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "ρT" => Representation.tprod ρQ ρW
local notation "πT" => lieTensorRepresentation πQ πW
local notation "ρF" => cmHarrisComplexCoefficientAction D ρ
local notation "Alt" q => (Fin r → ℂ) [⋀^Fin q]→L[ℝ] Vc

variable {q : ℕ}

/-- The form on the ball of the slice at `g ∈ G(𝔸_f)` of an alternating map with values in
`Forms ⊗ Wχ`, written in the coordinates of the chosen basis of `W`. -/
def cmHarrisCochainFormAt (c : 𝔤¹ [⋀^Fin q]→ₗ[ℂ] (Forms ⊗[ℂ] Wχ)) (g : Gf) :
    (Fin r → ℂ) → Alt q :=
  harrisCochainForm (cmHarrisCoefficientCoordinates K W)
    (isHarrisUnitaryDifferential_cmHarrisUnitaryCoefficientLie D C ρ)
    ((cmHarrisSliceTensor D C χ U ρ g).1.compAlternatingMap c)

omit [IsScalarTower ℚ F A] in
theorem cmHarrisCochainFormAt_apply (c : 𝔤¹ [⋀^Fin q]→ₗ[ℂ] (Forms ⊗[ℂ] Wχ)) (g : Gf)
    {x : Fin r → ℂ} (hx : x ∈ Ball) (w : Fin q → Fin r → ℂ) :
    cmHarrisCochainFormAt D C χ U ρ c g x w =
      cmHarrisCoefficientCoordinates K W (cmHarrisFormEval D C χ U ρ (harrisBallSectionAt I d x) g
        (c fun i => ιL (harrisBallLift I d (harrisBallInverseFrame I d x (w i))))) := by
  rw [cmHarrisCochainFormAt, harrisCochainForm_apply _ _ _ hx]
  rfl

omit [IsScalarTower ℚ F A] in
theorem cmHarrisCochainFormAt_of_not_mem (c : 𝔤¹ [⋀^Fin q]→ₗ[ℂ] (Forms ⊗[ℂ] Wχ)) (g : Gf)
    {x : Fin r → ℂ} (hx : x ∉ Ball) : cmHarrisCochainFormAt D C χ U ρ c g x = 0 :=
  harrisCochainForm_of_not_mem _ _ _ hx

omit [IsScalarTower ℚ F A] in
/-- On frames, the form of a relative cochain is the evaluation of the cochain. -/
theorem cmHarrisCochainFormAt_frame {c : 𝔤¹ [⋀^Fin q]→ₗ[ℂ] (Forms ⊗[ℂ] Wχ)}
    (hc : c ∈ (Q).cochains ρT πT q) (g : Gf) (h : G¹)
    (Y : Fin q → HarrisUnitaryLieModel (r + 1) I d) :
    cmHarrisCochainFormAt D C χ U ρ c g (h • o).val (fun i => harrisBallFrame h (Y i : Mx)) =
      cmHarrisCoefficientCoordinates K W (cmHarrisFormEval D C χ U ρ h g (c fun i => ιL (Y i))) := by
  have hf := mem_coefficientIntertwiners.mp (cmHarrisSliceTensor D C χ U ρ g).2
  rw [cmHarrisCochainFormAt, harrisCochainForm_frame
    (fun x i hi => by rw [LinearMap.compAlternatingMap_apply, hc.1.1 x i hi, map_zero])
    (fun k hk x => by
      rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply]
      exact (congrArg (cmHarrisSliceTensor D C χ U ρ g).1 (hc.2 ⟨k, hk⟩ x)).trans
        (hf.1 ⟨k, hk⟩ (c x)))]
  rfl

omit [IsScalarTower ℚ F A] in
/-- The form of the slice is invariant under right translation by the level. -/
theorem cmHarrisCochainFormAt_mul_level (c : 𝔤¹ [⋀^Fin q]→ₗ[ℂ] (Forms ⊗[ℂ] Wχ)) (g : Gf)
    (k : Kf) : cmHarrisCochainFormAt D C χ U ρ c (g * k.1) = cmHarrisCochainFormAt D C χ U ρ c g := by
  funext x
  by_cases hx : x ∈ Ball
  · ext w
    rw [cmHarrisCochainFormAt_apply D C χ U ρ c _ hx, cmHarrisCochainFormAt_apply D C χ U ρ c _ hx,
      cmHarrisFormEval_mul_level]
  · rw [cmHarrisCochainFormAt_of_not_mem D C χ U ρ c _ hx,
      cmHarrisCochainFormAt_of_not_mem D C χ U ρ c _ hx]

omit [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- The slice at `g` of a relative cochain is a relative cochain of the slice module. -/
theorem cmHarrisSliceTensor_comp_mem_cochains {c : 𝔤¹ [⋀^Fin q]→ₗ[ℂ] (Forms ⊗[ℂ] Wχ)}
    (hc : c ∈ (Q).cochains ρT πT q) (g : Gf) :
    (cmHarrisSliceTensor D C χ U ρ g).1.compAlternatingMap c ∈ (Q).cochains
      ((harrisUnitarySmoothCompactAction (r + 1) I d (Δ(g))).tprod ((ρc).comp (Kc).subtype))
      (lieTensorRepresentation (harrisUnitarySmoothLieAction (Δ(g))) ξc) q := by
  obtain ⟨hK, hL⟩ := mem_coefficientIntertwiners.mp (cmHarrisSliceTensor D C χ U ρ g).2
  refine ⟨⟨fun x i hi => ?_, fun y hy x => ?_⟩, fun k x => ?_⟩
  · rw [LinearMap.compAlternatingMap_apply, hc.1.1 x i hi, map_zero]
  · refine (hL y (c x)).symm.trans ?_
    rw [hc.1.2 y hy x, map_sum]
    rfl
  · exact (congrArg (cmHarrisSliceTensor D C χ U ρ g).1 (hc.2 k x)).trans (hK k (c x))

/-! ## Sections of the sheaf of forms -/

open Langlands.Sheaf.Equivariant SmoothFormDescent SmoothFormComplex LocalSectionDescent
  SmoothFormExactness

/-- The global form on the ball cover of an alternating map with values in `Forms ⊗ Wχ`:
`(z, g) ↦` the form of the slice at `g`, at `z`. -/
def cmHarrisCochainGlobalForm (c : 𝔤¹ [⋀^Fin q]→ₗ[ℂ] (Forms ⊗[ℂ] Wχ)) :
    (TopologicalSpace.Opens.map (cmHarrisBallProjection D C U)).obj ⊤ → Alt q :=
  fun x => cmHarrisCochainFormAt D C χ U ρ c x.1.2 x.1.1.1

omit [IsScalarTower ℚ F A] in
/-- The global form of a relative cochain is a global section of the sheaf of equivariant
smooth forms. -/
theorem cmHarrisCochainGlobalForm_mem {c : 𝔤¹ [⋀^Fin q]→ₗ[ℂ] (Forms ⊗[ℂ] Wχ)}
    (hc : c ∈ (Q).cochains ρT πT q) :
    cmHarrisCochainGlobalForm D C χ U ρ c ∈
      sections (cmHarrisBallProjection D C U)
        (forms (F := Vc) Ball Gf (isOpen_harrisNegativeBallSet r) q)
        (labelRel (actInv (cmHarrisCoverAction D C U hpos)) (actRT (CMHarrisCoverGroup D U) Gf))
        (fun k _ y => transform (actInv (cmHarrisCoverAction D C U hpos))
          (actCoeff (cmHarrisCoverCoefficient D U ρF)) q k y) ⊤ := by
  refine ⟨fun x => ?_, fun k x y hxy => ?_⟩
  · refine ⟨Ball, {t | x.1.2⁻¹ * t ∈ Kf}, cmHarrisCochainFormAt D C χ U ρ c x.1.2,
      ⟨isOpen_harrisNegativeBallSet r, ?_, fun u hu => ⟨hu, fun t _ => trivial⟩⟩, x.1.1.2, ?_,
      contDiffOn_harrisCochainForm _ _ _, fun t ht u hu => ?_⟩
    · exact (inverseOpposite U.obj).openSubgroup.isOpen.preimage
        (continuous_const.mul continuous_id)
    · change x.1.2⁻¹ * x.1.2 ∈ Kf
      rw [inv_mul_cancel]
      exact one_mem _
    · rw [slice_of_mem _ _ hu
        (show _ ∈ (TopologicalSpace.Opens.map (cmHarrisBallProjection D C U)).obj ⊤ from trivial)]
      change cmHarrisCochainFormAt D C χ U ρ c t u = cmHarrisCochainFormAt D C χ U ρ c x.1.2 u
      have ht' : t = x.1.2 * (⟨x.1.2⁻¹ * t, ht⟩ : Kf).1 := by simp
      rw [ht', cmHarrisCochainFormAt_mul_level]
  · have hx2 : y.1.2 = (σ).finiteAdelicDiagonal k.1 * x.1.2 * (k.2 : Gf)⁻¹ := hxy.2
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [transform_apply]
    obtain ⟨h', Y, hh', rfl⟩ := @exists_harrisBallFrame_eq r I _ _ d q y.1.1.1 y.1.1.2 v
    obtain ⟨h, rfl⟩ : ∃ h, h' = harrisNormOne hpos (C.rationalMap k.1) * h :=
      ⟨(harrisNormOne hpos (C.rationalMap k.1))⁻¹ * h', (mul_inv_cancel_left _ h').symm⟩
    have hinv : actInv (cmHarrisCoverAction D C U hpos) k =
        harrisBallMap (harrisNormOne hpos (C.rationalMap k.1))⁻¹ := by
      change harrisBallMap (harrisNormOne hpos (C.rationalMap (k⁻¹).1)) = _
      rw [Prod.fst_inv, map_inv, map_inv]
    have hx : x.1.1.1 = (h • o).val := by
      refine hxy.1.trans ?_
      rw [hinv, ← hh', harrisBallMap_val, ← mul_smul, inv_mul_cancel_left]
    have hw : (fun i => fderiv ℝ (actInv (cmHarrisCoverAction D C U hpos) k) y.1.1.1
        (harrisBallFrame (harrisNormOne hpos (C.rationalMap k.1) * h) (Y i : Mx))) =
        fun i => harrisBallFrame h (Y i : Mx) := by
      funext i
      rw [hinv, ← hh', ← harrisBallFrame_mul, inv_mul_cancel_left]
    change cmHarrisCochainFormAt D C χ U ρ c y.1.2 y.1.1.1 _ =
      ρF k.1 (cmHarrisCochainFormAt D C χ U ρ c x.1.2 x.1.1.1 _)
    beta_reduce
    rw [hw, hx, ← hh', hx2, cmHarrisCochainFormAt_frame D C χ U ρ hc,
      cmHarrisCochainFormAt_frame D C χ U ρ hc, cmHarrisFormEval_rational,
      cmHarrisCoefficientCoordinates_rational]

omit [IsScalarTower ℚ F A] in
/-- The slice of the global form at `g` is the form of the slice at `g`. -/
theorem slice_cmHarrisCochainGlobalForm (c : 𝔤¹ [⋀^Fin q]→ₗ[ℂ] (Forms ⊗[ℂ] Wχ)) (g : Gf) :
    slice _ (cmHarrisCochainGlobalForm D C χ U ρ c) g = cmHarrisCochainFormAt D C χ U ρ c g := by
  funext u
  by_cases hu : u ∈ Ball
  · exact slice_of_mem _ _ hu
      (show _ ∈ (TopologicalSpace.Opens.map (cmHarrisBallProjection D C U)).obj ⊤ from trivial)
  · rw [slice, dite_eq_right_of_eq_false (eq_false fun h => hu h.1), cmHarrisCochainFormAt_of_not_mem D C χ U ρ c _ hu]

omit [IsScalarTower ℚ F A] in
/-- The exterior derivative of the global form of a relative cochain `c` is the global form of
a cochain `c'` whose values are the Chevalley–Eilenberg differential of `c`. -/
theorem formDeriv_cmHarrisCochainGlobalForm {c : 𝔤¹ [⋀^Fin q]→ₗ[ℂ] (Forms ⊗[ℂ] Wχ)}
    {c' : 𝔤¹ [⋀^Fin (q + 1)]→ₗ[ℂ] (Forms ⊗[ℂ] Wχ)} (hc : c ∈ (Q).cochains ρT πT q)
    (hc' : c' ∈ (Q).cochains ρT πT (q + 1)) (hd : chevalleyEilenbergDifferential πT q c = ⇑c') :
    formDeriv _ (cmHarrisCochainGlobalForm D C χ U ρ c) =
      cmHarrisCochainGlobalForm D C χ U ρ c' := by
  funext x
  rw [formDeriv, slice_cmHarrisCochainGlobalForm]
  refine extDeriv_harrisCochainForm _ _ _ _ (cmHarrisSliceTensor_comp_mem_cochains D C χ U ρ hc _)
    (cmHarrisSliceTensor_comp_mem_cochains D C χ U ρ hc' _) ?_ x.1.1.2
  funext y
  rw [HarishChandraPair.chevalleyEilenbergDifferential_compAlternatingMap, hd]
  rfl

/-! ## The cochain map to global forms -/

omit [IsScalarTower ℚ F A] in
theorem cmHarrisCochainFormAt_add (c c' : 𝔤¹ [⋀^Fin q]→ₗ[ℂ] (Forms ⊗[ℂ] Wχ)) (g : Gf) :
    cmHarrisCochainFormAt D C χ U ρ (c + c') g =
      cmHarrisCochainFormAt D C χ U ρ c g + cmHarrisCochainFormAt D C χ U ρ c' g := by
  funext x
  by_cases hx : x ∈ Ball
  · refine ContinuousAlternatingMap.ext fun w => ?_
    rw [Pi.add_apply, ContinuousAlternatingMap.add_apply,
      cmHarrisCochainFormAt_apply D C χ U ρ _ _ hx, cmHarrisCochainFormAt_apply D C χ U ρ _ _ hx,
      cmHarrisCochainFormAt_apply D C χ U ρ _ _ hx, add_apply, map_add, map_add]
  · rw [Pi.add_apply, cmHarrisCochainFormAt_of_not_mem D C χ U ρ _ _ hx,
      cmHarrisCochainFormAt_of_not_mem D C χ U ρ _ _ hx,
      cmHarrisCochainFormAt_of_not_mem D C χ U ρ _ _ hx, add_zero]

omit [IsScalarTower ℚ F A] in
theorem cmHarrisCochainFormAt_smul (a : ℂ) (c : 𝔤¹ [⋀^Fin q]→ₗ[ℂ] (Forms ⊗[ℂ] Wχ)) (g : Gf) :
    cmHarrisCochainFormAt D C χ U ρ (a • c) g = a • cmHarrisCochainFormAt D C χ U ρ c g := by
  funext x
  by_cases hx : x ∈ Ball
  · refine ContinuousAlternatingMap.ext fun w => ?_
    rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      cmHarrisCochainFormAt_apply D C χ U ρ _ _ hx, cmHarrisCochainFormAt_apply D C χ U ρ _ _ hx,
      smul_apply, map_smul, map_smul]
  · rw [Pi.smul_apply, cmHarrisCochainFormAt_of_not_mem D C χ U ρ _ _ hx,
      cmHarrisCochainFormAt_of_not_mem D C χ U ρ _ _ hx]
    refine ContinuousAlternatingMap.ext fun w => ?_
    simp

/-- The global section of the sheaf of equivariant forms defined by a relative cochain. -/
def cmHarrisCochainSection (q : ℕ) :
    (Q).cochains ρT πT q →ₗ[ℂ]
      sections (cmHarrisBallProjection D C U)
        (forms (F := Vc) Ball Gf (isOpen_harrisNegativeBallSet r) q)
        (labelRel (actInv (cmHarrisCoverAction D C U hpos)) (actRT (CMHarrisCoverGroup D U) Gf))
        (fun k _ y => transform (actInv (cmHarrisCoverAction D C U hpos))
          (actCoeff (cmHarrisCoverCoefficient D U ρF)) q k y) ⊤ where
  toFun c := ⟨cmHarrisCochainGlobalForm D C χ U ρ c.1,
    cmHarrisCochainGlobalForm_mem D C χ U ρ hpos c.2⟩
  map_add' c c' := Subtype.ext <| funext fun x => by
    change cmHarrisCochainFormAt D C χ U ρ (c.1 + c'.1) x.1.2 x.1.1.1 =
      cmHarrisCochainFormAt D C χ U ρ c.1 x.1.2 x.1.1.1 +
        cmHarrisCochainFormAt D C χ U ρ c'.1 x.1.2 x.1.1.1
    rw [cmHarrisCochainFormAt_add]
    rfl
  map_smul' a c := Subtype.ext <| funext fun x => by
    change cmHarrisCochainFormAt D C χ U ρ (a • c.1) x.1.2 x.1.1.1 =
      a • cmHarrisCochainFormAt D C χ U ρ c.1 x.1.2 x.1.1.1
    rw [cmHarrisCochainFormAt_smul]
    rfl

omit [IsScalarTower ℚ F A] in
theorem cmHarrisCochainSection_apply (c : (Q).cochains ρT πT q) :
    (cmHarrisCochainSection D C χ U ρ hpos q c).1 = cmHarrisCochainGlobalForm D C χ U ρ c.1 :=
  rfl

open Langlands.Cohomology.CompactScalarExtensionMap

local notation "Ωs" => sectionsComplex (cmHarrisFormComplex D C U hpos ρF)

omit [IsScalarTower ℚ F A] in
/-- The section map commutes with the differentials. -/
theorem cmHarrisCochainSection_d {c : (Q).cochains ρT πT q} {c' : (Q).cochains ρT πT (q + 1)}
    (hd : chevalleyEilenbergDifferential πT q c.1 = ⇑c'.1) :
    ((Ωs).d q (q + 1)).hom (cmHarrisCochainSection D C χ U ρ hpos q c) =
      cmHarrisCochainSection D C χ U ρ hpos (q + 1) c' := by
  rw [CategoryTheory.Functor.mapHomologicalComplex_obj_d, formComplex_d]
  exact Subtype.ext (formDeriv_cmHarrisCochainGlobalForm D C χ U ρ c.2 c'.2 hd)

/-- **Relative cohomology to global forms.** The map from the relative Lie algebra cohomology
of `Forms ⊗ Wχ` to the cohomology of the complex of global equivariant forms on the ball cover,
sending a cocycle to its global form. -/
def cmHarrisCochainCohomologyMap (q : ℕ) :
    (Q).cohomology ρT πT q →ₗ[ℂ] (Ωs).homology q :=
  relativeCohomologyToHomology (Q) (Ωs) (fun q => cmHarrisCochainSection D C χ U ρ hpos q)
    (fun _ _ _ hd => cmHarrisCochainSection_d D C χ U ρ hpos hd) q

end PEL.HarrisTaylorCMWeilLevel

end Langlands.Shimura
