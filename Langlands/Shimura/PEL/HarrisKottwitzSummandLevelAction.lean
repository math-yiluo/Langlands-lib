import Langlands.Representation.Families.RenardFamilyFixedTensorProof
import Langlands.Shimura.PEL.HarrisKottwitzLevelColumn

/-! # The finite-level tensor action in a canonical automorphic summand -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.HarishChandraSchwartz
  Langlands.Renard.AlgebraicFamily
open LevelHecke

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "Ga" => AdelicGroupPoints ℚ G
local notation "Gf" => (s).FiniteAdelicPoints
local notation "Z" => Subgroup.center ((s).Points ℝ)
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)

local instance summandLevelFiniteMeasurableSpace : MeasurableSpace Gf := borel _
local instance summandLevelFiniteBorelSpace : BorelSpace Gf := ⟨rfl⟩

variable {d N : ℕ} {hG : IsConnectedReductive D.rationalGroupScheme}
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  {rho : MatrixRepresentation D.rationalGroupScheme (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}
  {J : D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V}
  (T : D.AutomorphicTensorFactors C J.toForms)

local notation "F₀" => canonicalL2FiniteSubmodule hG K₀
local notation "π[" χ "]" => twist (finiteScaleTwistCharacter s χ)⁻¹ T.finiteAction
local notation "B" => D.harrisFiniteRightAction hG

/-- Realize tensors with a finite level-fixed vector in the canonical Hilbert space. -/
def AutomorphicTensorFactors.levelFixedTensorMap (K : CompactOpenLevel Gf) (χ : Z →* ℂˣ) :
    (T.archimedean ⊗[ℂ] fixedVectors π[χ] K.subgroup) →ₗ[ℂ] L₂ :=
  (V ⊓ F₀).subtype ∘ₗ T.realization.toLinearMap ∘ₗ
    (fixedVectors π[χ] K.subgroup).subtype.lTensor T.archimedean

omit [Module.Finite ℚ A] in
private theorem level_finiteTwist_apply (K : CompactOpenLevel Gf) (χ : Z →* ℂˣ)
    (k : K.subgroup) : π[χ] k.val = T.finiteAction k.val := by
  let θ := finiteScaleTwistCharacter s χ
  have hθ : θ k.val = 1 :=
    (le_finiteScaleTwistCharacter_ker_of_compact s χ K.isCompact) k.prop
  ext v
  change ((θ⁻¹ k.val : ℂˣ) : ℂ) • T.finiteAction k.val v = T.finiteAction k.val v
  rw [MonoidHom.inv_apply, hθ, inv_one, Units.val_one, one_smul]

/-- The finite tensor factor remains admissible after the inverse scale twist. -/
theorem AutomorphicTensorFactors.finiteScaleTwist_isAdmissible (χ : Z →* ℂˣ) :
    Langlands.IsAdmissible π[χ] := by
  have h : (finiteScaleTwistCharacter s χ)⁻¹ = finiteScaleTwistCharacter s χ⁻¹ := by
    apply MonoidHom.ext
    intro g
    simp only [MonoidHom.inv_apply, finiteScaleTwistCharacter_apply]
  change Langlands.IsAdmissible (twist (finiteScaleTwistCharacter s χ)⁻¹ T.finiteAction)
  rw [h]
  exact (isAdmissible_finiteScaleTwist_iff s χ⁻¹ T.finiteAction).mpr T.finiteAdmissible

set_option maxHeartbeats 6600000 in
/-- Every level-fixed algebraic vector of the summand comes from the tensor
product with the level space of the inverse-scale finite factor. -/
theorem AutomorphicTensorFactors.mem_range_levelFixedTensorMap
    (K : CompactOpenLevel Gf) (χ : Z →* ℂˣ)
    {x : L₂} (hx : x ∈ V ⊓ F₀) (hxK : ∀ k : K.subgroup, B k.val x = x) :
    x ∈ LinearMap.range (T.levelFixedTensorMap D C K χ) := by
  let π := π[χ]
  let t := T.realization.symm ⟨x, hx⟩
  have ht : (T.realization t).val = x :=
    congrArg Subtype.val (T.realization.apply_symm_apply ⟨x, hx⟩)
  have hfix (k : K.subgroup) : (π k.val).lTensor T.archimedean t = t := by
    change (π[χ] k.val).lTensor T.archimedean t = t
    rw [level_finiteTwist_apply D C T K χ]
    apply T.realization.injective
    apply Subtype.ext
    rw [← T.finiteTranslation_realization D C k.val t]
    change B k.val (T.realization t).val = _
    rw [ht]
    exact hxK k
  have hcmp := (fixedTensorComparison_of_smooth (E := T.archimedean) π
    (T.finiteScaleTwist_isAdmissible D C χ).1 K.openSubgroup K.isCompact).2
  have hmem : t ∈ fixedVectors ((Representation.trivial ℂ Gf T.archimedean).tprod π) K.subgroup := by
    intro k
    have he : (Representation.trivial ℂ Gf T.archimedean).tprod π k.val =
        (π k.val).lTensor T.archimedean := by
      apply TensorProduct.ext'
      intro u v
      rfl
    change (Representation.trivial ℂ Gf T.archimedean).tprod π k.val t = t
    rw [he]
    exact hfix k
  obtain ⟨w, hw⟩ := hcmp ▸ hmem
  refine ⟨w, ?_⟩
  change (T.realization ((fixedVectors π K.subgroup).subtype.lTensor T.archimedean w)).val = x
  rw [hw, ht]

/-- The finite operator associated with a level Hecke element intertwines the
finite action on the tensor product of level-fixed vectors. -/
theorem AutomorphicTensorFactors.levelFixedTensorMap_hecke
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf) (χ : Z →* ℂˣ)
    (mf : Measure Gf) [mf.IsHaarMeasure] (hmf : mf (K.subgroup : Set Gf) = 1)
    (a : LevelHeckeAlgebra ℂ K.subgroup) :
    let L := T.levelFixedTensorMap D C K χ
    let Bₐ := D.harrisFiniteIntegratedAction hG mf χ (toSchwartzBruhat K a)
    Bₐ.toLinearMap.comp L = L.comp
      ((Algebra.lsmul ℂ ℂ (fixedVectors π[χ] K.subgroup)
        (A := LevelHeckeAlgebra ℂ K.subgroup) a).lTensor T.archimedean) := by
  apply TensorProduct.ext'
  intro u v
  change D.harrisFiniteIntegratedAction hG mf χ (toSchwartzBruhat K a)
      (T.realization (u ⊗ₜ[ℂ] v.val)).val = (T.realization (u ⊗ₜ[ℂ] (a • v).val)).val
  rw [harrisFiniteIntegratedAction_apply]
  exact T.integral_finiteWeightedHecke_smul_realization D C K.openSubgroup.isOpen mf hmf χ a u v

set_option maxHeartbeats 6600000 in
/-- Two bounded operators agreeing on the finite-level tensors agree on all
Hilbert vectors of the level-fixed summand. -/
theorem AutomorphicTensorFactors.eqOn_levelFixed_of_comp_tensor
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf) (χ : Z →* ℂˣ)
    (hK₀ : IsCompact (K₀ : Set Ga)) (hVc : IsClosed (V : Set L₂))
    (hVi : ∀ a : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG a x ∈ V)
    (S R : L₂ →L[ℂ] L₂)
    (hSR : S.toLinearMap.comp (T.levelFixedTensorMap D C K χ) =
      R.toLinearMap.comp (T.levelFixedTensorMap D C K χ))
    {x : L₂} (hx : x ∈ V) (hxK : ∀ k : K.subgroup, B k.val x = x) :
    S x = R x := by
  have h := D.mem_closure_finiteSubmodule_levelFixed hG K K₀ hK₀ V hVc hVi hx hxK
  refine closure_minimal ?_ (isClosed_eq S.continuous R.continuous) h
  rintro y ⟨hy, hyK⟩
  obtain ⟨w, rfl⟩ := T.mem_range_levelFixedTensorMap D C K χ hy hyK
  exact LinearMap.congr_fun hSR w

end Langlands.Shimura.CentralSimpleUnitaryData
