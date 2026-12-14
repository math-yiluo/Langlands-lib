import Langlands.Representation.RealReductive.CompactCartanIntegrate
import Langlands.Representation.RealReductive.CompactCartanRootOperators
import Langlands.Representation.RealReductive.Vogan.CompactTypes
import Langlands.Representation.RealReductive.KTypeDifferential
import Langlands.Representation.RealReductive.ZeroReductiveInnerType

/-! # Integrating finite-dimensional compact Lie algebra modules -/

noncomputable section

open Langlands.Archimedean Langlands.LinearLieGroup Filter Topology
open scoped TensorProduct
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] AdjointEnd.normedRing AdjointEnd.normedAlgebra AdjointEnd.completeSpace
  AdjointEnd.normedAlgebraReal
attribute [local instance high] AdjointEnd.normedSpaceReal

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {μ : 𝔱 →ₗ[ℝ] ℂ}

local notation "L" => R.complexLieAlgebra
local notation "K" => R.kAlgebra

theorem compactLieActionExponential_eq_one_of_period (ht : R.IsCompactCartan 𝔱)
    {d : K →ₗ⁅ℂ⁆ Module.End ℂ V} {x : V} (hμ : R.IsAnalyticallyIntegral 𝔱 μ)
    (hx : x ∈ R.compactCartanKWeightSpace ht d μ) (hcyc : cyclicLieSubmodule d x = ⊤)
    (X : 𝔱) (hX : R.exp X = 1) :
    lieActionExponential (d (R.complexCartanInKEquiv ht (R.complexCartanOne X))) = 1 := by
  let Z : K := R.complexCartanInKEquiv ht (R.complexCartanOne X)
  let T := lieActionExponential (d Z)
  obtain ⟨ξ, _, hξ⟩ := hμ
  have he : Complex.exp (μ X) = 1 := by simpa using (hξ X 1 hX.symm).symm
  have hfix : T x = x := by
    rw [show T x = _ from lieActionExponential_apply_of_eq_smul
      ((R.mem_compactCartanKWeightSpace ht).mp hx X), he, one_smul]
  have hz : (Z : L) = (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra) := by
    rw [show (Z : L) = _ from R.coe_complexCartanInKEquiv ht _, R.coe_complexCartanOne]
  have hs : cyclicLieSubmodule d x ≤ (T - 1).ker := by
    refine cyclicLieSubmodule_le_of_stable d _ (fun Y y hy => ?_) (by simp [hfix])
    have heq : expAd K Z Y = Y := by
      apply Subtype.ext
      have hm := LinearMap.congr_fun (expAd_comp_of_lie R.kAlgebra.incl.toLinearMap
        (fun _ _ => rfl) Z) Y
      change expAd L (Z : L) (Y : L) = (expAd K Z Y : L) at hm
      rw [← hm, hz, ← R.complexAdjointUnits_exp, hX, map_one]
      rfl
    have hc : T * d Y = d Y * T := by
      simpa only [heq] using lieActionExponential_mul d Z Y
    change (T - 1) (d Y y) = 0
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hy ⊢
    exact (LinearMap.congr_fun hc y).trans (congrArg (d Y) hy)
  rw [hcyc, top_le_iff, LinearMap.ker_eq_top, sub_eq_zero] at hs
  exact hs

section Real
variable [Module ℝ V] [IsScalarTower ℝ ℂ V] [SMulCommClass ℂ ℝ V]
  (d : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- An ambient real-linear map agreeing with the differential on the compact Lie algebra. -/
def ambientCompactLieAction : A →ₗ[ℝ] Module.End ℂ V :=
  let D := (LinearMap.exists_extend (p := R.kAlgebra.toSubmodule) d.toLinearMap).choose
  ((D.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ R.lieAlgebra 1)).comp
    (subspaceProj R.lieAlgebra.toSubmodule).toLinearMap

omit [FiniteDimensional ℂ V] in
theorem ambientCompactLieAction_coe (X : R.lieAlgebra) (Y : K)
    (hY : (Y : L) = (1 : ℂ) ⊗ₜ[ℝ] X) : R.ambientCompactLieAction d X = d Y := by
  let D := (LinearMap.exists_extend (p := R.kAlgebra.toSubmodule) d.toLinearMap).choose
  change D ((1 : ℂ) ⊗ₜ[ℝ] (subspaceProj R.lieAlgebra.toSubmodule X)) = _
  rw [subspaceProj_coe, ← hY]
  exact LinearMap.congr_fun (LinearMap.exists_extend (p := R.kAlgebra.toSubmodule)
    d.toLinearMap).choose_spec Y

theorem preservesLieBracketOn_ambientCompactLieAction :
    PreservesLieBracketOn R.compactToUnits.range (R.ambientCompactLieAction d) := by
  intro X hX Y hY
  change X ∈ R.compactLieAlgebra at hX
  change Y ∈ R.compactLieAlgebra at hY
  rw [R.compactLieAlgebra_eq_map_realKAlgebra] at hX hY
  obtain ⟨x, hx, rfl⟩ := hX
  obtain ⟨y, hy, rfl⟩ := hY
  let a := R.compactTmul 1 ⟨x, hx⟩
  let b := R.compactTmul 1 ⟨y, hy⟩
  have hab : (⁅a, b⁆ : K).val = (1 : ℂ) ⊗ₜ[ℝ] (@Bracket.bracket R.lieAlgebra R.lieAlgebra _ x y : R.lieAlgebra) := by
    change ((1 : ℂ) * 1) ⊗ₜ[ℝ] (@Bracket.bracket R.lieAlgebra R.lieAlgebra _ x y : R.lieAlgebra) = _
    rw [one_mul]
  change R.ambientCompactLieAction d (@Bracket.bracket R.lieAlgebra R.lieAlgebra _ x y : R.lieAlgebra) =
    R.ambientCompactLieAction d x * R.ambientCompactLieAction d y -
      R.ambientCompactLieAction d y * R.ambientCompactLieAction d x
  rw [R.ambientCompactLieAction_coe d _ _ hab, R.ambientCompactLieAction_coe d x a rfl,
    R.ambientCompactLieAction_coe d y b rfl]
  exact d.map_lie a b

variable (ρ : Representation ℂ R.maximalCompact V)
  (hρ : ∀ (k : R.maximalCompact) (X : A), X ∈ R.compactLieAlgebra →
    R.compactToUnits k = expUnit A X → ρ k = lieActionExponential (R.ambientCompactLieAction d X))

include hρ in
private theorem compact_deriv (γ : ℝ → R.maximalCompact) (X : K)
    (hγ : R.IsPairTangent γ X) : HasDerivAt (fun t => ρ (γ t)) (d X) 0 := by
  obtain ⟨h0, Y, heq, hY⟩ := hγ
  let a (t : ℝ) := (R.compactToUnits (γ t) : A)
  have ha : HasDerivAt a (Y : A) 0 := hY
  have ha0 : a 0 = 1 := by simp [a, h0]
  let H := isExpLieAlgebra_of_isClosed R.compactToUnits.range R.isClosed_compactToUnits_range
  let l := (expPartialHomeomorph A).symm
  let D := (R.ambientCompactLieAction d).toContinuousLinearMap
  have hl : HasDerivAt (fun t => l (a t)) (Y : A) 0 :=
    (hasFDerivAt_expSymm_one (𝔸 := A)).comp_hasDerivAt_of_eq 0 ha ha0.symm
  have hd : HasDerivAt (fun t => D (l (a t))) (d X) 0 := by
    rw [← R.ambientCompactLieAction_coe d Y X heq]
    exact D.hasFDerivAt.comp_hasDerivAt 0 hl
  have he := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Module.End ℂ V)).comp_hasDerivAt_of_eq
    0 hd (by simp only [ha0, l, expPartialHomeomorph_symm_one, map_zero])
  refine he.congr_of_eventuallyEq ?_
  have hmem : a 0 ∈ H.nhdOne := ha0.symm ▸ H.one_mem_nhdOne
  filter_upwards [ha.continuousAt (H.isOpen_nhdOne.mem_nhds hmem)] with t ht
  exact hρ (γ t) (l (a t)) (H.symm_mem_lie (x := R.compactToUnits.rangeRestrict (γ t)) ht)
    (Units.ext (H.exp_symm ht).symm)

include hρ in
private theorem compact_pair_of_exp (hc : Continuous ρ) : R.compactPair.IsGKModule ρ d := by
  let ev (v : V) (ℓ : V →ₗ[ℂ] ℂ) :=
    (ℓ.comp (LinearMap.applyₗ (R := ℂ) (M := V) (M₂ := V) v)).toContinuousLinearMap
  have hd : R.IsKTypeDifferential ρ d := by
    refine ⟨fun v ℓ => (ev v ℓ).continuous.comp hc, fun γ X hγ v ℓ => ?_⟩
    exact ((ev v ℓ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (R.compact_deriv d ρ hρ γ X hγ)
  exact ⟨fun _ => by unfold FiniteVectors.IsFiniteVector; infer_instance,
    hd.1, hd.2, fun k X v => hd.map_apply_conj k X v⟩

end Real

/-- An analytically integral cyclic weight suffices to integrate a finite-dimensional
compact Lie algebra representation to a module of the compact pair. -/
theorem exists_compactPair_of_weight [ConnectedSpace G] (ht : R.IsCompactCartan 𝔱)
    {d : K →ₗ⁅ℂ⁆ Module.End ℂ V} {x : V} (hμ : R.IsAnalyticallyIntegral 𝔱 μ)
    (hx : x ∈ R.compactCartanKWeightSpace ht d μ) (hcyc : cyclicLieSubmodule d x = ⊤) :
    ∃ ρ : Representation ℂ R.maximalCompact V, R.compactPair.IsGKModule ρ d := by
  let := Module.compHom V (algebraMap ℝ ℂ)
  have : IsScalarTower ℝ ℂ V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : SMulCommClass ℂ ℝ V := ⟨fun c r x => smul_comm c (algebraMap ℝ ℂ r) x⟩
  have hp : ∀ X ∈ (𝔱 ⊓ R.realKAlgebra).toSubmodule.map R.lieAlgebra.toSubmodule.subtype,
      expUnit A X = 1 → expUnit (Module.End ℂ V) (R.ambientCompactLieAction d X) = 1 := by
    rintro _ ⟨X, hX, rfl⟩ he
    have heXP : R.exp X = 1 := R.toUnits_injective (by rw [R.toUnits_exp, map_one]; exact he)
    apply Units.ext
    change lieActionExponential (R.ambientCompactLieAction d X) = 1
    let Z : 𝔱 := ⟨X, hX.1⟩
    rw [R.ambientCompactLieAction_coe d X (R.complexCartanInKEquiv ht (R.complexCartanOne Z))
      (by rw [R.coe_complexCartanInKEquiv, R.coe_complexCartanOne])]
    exact R.compactLieActionExponential_eq_one_of_period ht hμ hx hcyc Z heXP
  obtain ⟨f, hf, he⟩ := (R.preservesLieBracketOn_ambientCompactLieAction d).exists_continuous_hom
    R.isCompact_compactToUnits_range R.isInvariantPositiveForm_compactToUnits_range
    (R.isConnected_compact_image ht) (isMaximalCommutative_inf_realKAlgebra ht.isEllipticCartan) hp
  let ρ : Representation ℂ R.maximalCompact V :=
    (Units.coeHom _).comp (f.comp R.compactToUnits.rangeRestrict)
  have hc : Continuous ρ := Units.continuous_val.comp (hf.comp
    (R.isClosedEmbedding_compactToUnits.continuous.subtype_mk fun k => ⟨k, rfl⟩))
  refine ⟨ρ, R.compact_pair_of_exp d ρ ?_ hc⟩
  intro k X hX hk
  change (f (R.compactToUnits.rangeRestrict k) : Module.End ℂ V) = _
  rw [show R.compactToUnits.rangeRestrict k =
    ⟨expUnit A X, expUnit_mem_of_mem_lieSubmodule R.isClosed_compactToUnits_range hX⟩ from
      Subtype.ext hk, he X hX]
  rfl

end Langlands.RealReductive.RealReductiveGroup
