import Langlands.Geometry.Manifold.LinearLieGroup.CompactIntegration
import Langlands.Representation.RealReductive.CompactCartanLieExponential
import Langlands.Representation.RealReductive.EllipticCartanSubgroupExpProof
import Langlands.Representation.RealReductive.ConnectedCompactCartan
import Langlands.Representation.RealReductive.HarishChandraModule

/-! # Integrating finite-dimensional cyclic Lie actions to the maximal compact subgroup -/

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

section Real
variable [Module ℝ V] [IsScalarTower ℝ ℂ V] [SMulCommClass ℂ ℝ V]
  (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- Extend the real restriction of a complex Lie action to the ambient associative algebra
by projection onto the real Lie algebra. -/
def ambientLieAction : A →ₗ[ℝ] Module.End ℂ V :=
  ((d.toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ R.lieAlgebra 1)).comp
    (subspaceProj R.lieAlgebra.toSubmodule).toLinearMap

omit [FiniteDimensional ℂ V] in
theorem ambientLieAction_coe (X : R.lieAlgebra) :
    R.ambientLieAction d X = d ((1 : ℂ) ⊗ₜ[ℝ] X) := by
  change d ((1 : ℂ) ⊗ₜ[ℝ] (subspaceProj R.lieAlgebra.toSubmodule X)) = _
  rw [subspaceProj_coe]

theorem preservesLieBracketOn_ambientLieAction :
    PreservesLieBracketOn R.compactToUnits.range (R.ambientLieAction d) := by
  intro X hX Y hY
  have h : R.compactLieAlgebra ≤ R.lieAlgebra.toSubmodule := by
    rw [R.compactLieAlgebra_eq_map_realKAlgebra]
    rintro _ ⟨Z, _, rfl⟩
    exact Z.property
  let x : R.lieAlgebra := ⟨X, h hX⟩
  let y : R.lieAlgebra := ⟨Y, h hY⟩
  change R.ambientLieAction d (⁅x,y⁆ : R.lieAlgebra) =
    R.ambientLieAction d x * R.ambientLieAction d y - R.ambientLieAction d y * R.ambientLieAction d x
  rw [R.ambientLieAction_coe, R.ambientLieAction_coe, R.ambientLieAction_coe]
  have he := d.map_lie ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)
  change d (((1 : ℂ) * 1) ⊗ₜ[ℝ] ⁅x, y⁆) = _ at he
  rw [one_mul] at he
  exact he

variable [ConnectedSpace G]

theorem isConnected_compact_image (h𝔱 : R.IsCompactCartan 𝔱) :
    IsConnected (R.compactToUnits.range : Set Aˣ) := by
  let e := R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan h𝔱)
  have : ConnectedSpace R.zeroGroup := e.symm.surjective.connectedSpace e.symm.continuous
  exact R.isConnected_compactToUnits_range

theorem exists_compact_hom_of_weight (h𝔱 : R.IsCompactCartan 𝔱)
    (hμ : R.IsAnalyticallyIntegral 𝔱 μ) {x : V} (hx : x ∈ R.compactCartanWeightSpace d μ)
    (hcyc : cyclicLieSubmodule d x = ⊤) :
    ∃ f : R.compactToUnits.range →* (Module.End ℂ V)ˣ, Continuous f ∧
      ∀ X (hX : X ∈ R.compactLieAlgebra),
        f ⟨expUnit A X, expUnit_mem_of_mem_lieSubmodule R.isClosed_compactToUnits_range hX⟩ =
          expUnit (Module.End ℂ V) (R.ambientLieAction d X) := by
  apply (R.preservesLieBracketOn_ambientLieAction d).exists_continuous_hom
    R.isCompact_compactToUnits_range R.isInvariantPositiveForm_compactToUnits_range
    (R.isConnected_compact_image h𝔱) (isMaximalCommutative_inf_realKAlgebra h𝔱.isEllipticCartan)
  rintro _ ⟨X, hX, rfl⟩ he
  have hp : R.exp X = 1 := R.toUnits_injective (by rw [R.toUnits_exp, map_one]; exact he)
  apply Units.ext
  change lieActionExponential (R.ambientLieAction d X) = 1
  rw [R.ambientLieAction_coe]
  exact R.lieActionExponential_eq_one_of_period hμ hx hcyc ⟨X, hX.1⟩ hp

variable (ρ : Representation ℂ R.maximalCompact V)
  (hρ : ∀ (k : R.maximalCompact) (X : A), X ∈ R.compactLieAlgebra →
    R.compactToUnits k = expUnit A X → ρ k = lieActionExponential (R.ambientLieAction d X))

omit [ConnectedSpace G] in
include hρ in
theorem hasDerivAt_of_compact_exp (γ : ℝ → R.maximalCompact) (X : R.complexLieAlgebra)
    (hγ : R.IsPairTangent γ X) : HasDerivAt (fun t => ρ (γ t)) (d X) 0 := by
  obtain ⟨h0, Y, rfl, hY⟩ := hγ
  let a (t : ℝ) := (R.compactToUnits (γ t) : A)
  have ha : HasDerivAt a (Y : A) 0 := hY
  have ha0 : a 0 = 1 := by simp [a, h0]
  let H := isExpLieAlgebra_of_isClosed R.compactToUnits.range R.isClosed_compactToUnits_range
  let l := (expPartialHomeomorph A).symm
  let D := (R.ambientLieAction d).toContinuousLinearMap
  have hl : HasDerivAt (fun t => l (a t)) (Y : A) 0 :=
    (hasFDerivAt_expSymm_one (𝔸 := A)).comp_hasDerivAt_of_eq 0 ha ha0.symm
  have hd : HasDerivAt (fun t => D (l (a t))) (d ((1 : ℂ) ⊗ₜ[ℝ] Y)) 0 := by
    rw [← R.ambientLieAction_coe d Y]
    exact D.hasFDerivAt.comp_hasDerivAt 0 hl
  have he := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Module.End ℂ V)).comp_hasDerivAt_of_eq
    0 hd (by simp only [ha0, l, expPartialHomeomorph_symm_one, map_zero])
  refine he.congr_of_eventuallyEq ?_
  have hmem : a 0 ∈ H.nhdOne := ha0.symm ▸ H.one_mem_nhdOne
  filter_upwards [ha.continuousAt (H.isOpen_nhdOne.mem_nhds hmem)] with t ht
  exact hρ (γ t) (l (a t)) (H.symm_mem_lie (x := R.compactToUnits.rangeRestrict (γ t)) ht)
    (Units.ext (H.exp_symm ht).symm)

include hρ in
theorem intertwine_of_compact_exp (h𝔱 : R.IsCompactCartan 𝔱) (k : R.maximalCompact)
    (Y : R.complexLieAlgebra) : ρ k * d Y = d (R.pairAdjoint k Y) * ρ k := by
  obtain ⟨X, hX, he⟩ := subset_expUnit_image_of_isCompact
    R.isInvariantPositiveForm_compactToUnits_range le_rfl R.isCompact_compactToUnits_range
    (R.isConnected_compact_image h𝔱) (show R.compactToUnits k ∈ R.compactToUnits.range from ⟨k, rfl⟩)
  change X ∈ R.compactLieAlgebra at hX
  rw [R.compactLieAlgebra_eq_map_realKAlgebra] at hX
  obtain ⟨Z, hZ, rfl⟩ := hX
  have hk : R.exp Z = k.val := R.toUnits_injective (by rw [R.toUnits_exp]; exact he)
  have hm : (Z : A) ∈ R.compactLieAlgebra := by
    rw [R.compactLieAlgebra_eq_map_realKAlgebra]
    exact ⟨Z, hZ, rfl⟩
  rw [hρ k Z hm he.symm, R.ambientLieAction_coe, R.lieActionExponential_mul_exp, hk]
  rfl

include hρ in
theorem isGKModule_of_compact_exp (h𝔱 : R.IsCompactCartan 𝔱) (hc : Continuous ρ) :
    R.IsGKModule ρ d := by
  let ev (v : V) (ℓ : V →ₗ[ℂ] ℂ) :=
    (ℓ.comp (LinearMap.applyₗ (R := ℂ) (M := V) (M₂ := V) v)).toContinuousLinearMap
  refine ⟨fun _ => by unfold FiniteVectors.IsFiniteVector; infer_instance,
    fun v ℓ => (ev v ℓ).continuous.comp hc, ?_, ?_⟩
  · intro γ X hγ v ℓ
    exact ((ev v ℓ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (R.hasDerivAt_of_compact_exp d ρ hρ γ X hγ)
  · intro k X v
    exact LinearMap.congr_fun (R.intertwine_of_compact_exp d ρ hρ h𝔱 k X) v

end Real

/-- A finite-dimensional cyclic Lie module generated by an analytically integral weight
vector carries a compatible action of the maximal compact subgroup. -/
theorem exists_isGKModule_of_weight [ConnectedSpace G] (h𝔱 : R.IsCompactCartan 𝔱)
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} (hμ : R.IsAnalyticallyIntegral 𝔱 μ)
    {x : V} (hx : x ∈ R.compactCartanWeightSpace d μ) (hcyc : cyclicLieSubmodule d x = ⊤) :
    ∃ ρ : Representation ℂ R.maximalCompact V, R.IsGKModule ρ d := by
  let := Module.compHom V (algebraMap ℝ ℂ)
  have : IsScalarTower ℝ ℂ V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : SMulCommClass ℂ ℝ V := ⟨fun c r x => smul_comm c (algebraMap ℝ ℂ r) x⟩
  obtain ⟨f, hf, he⟩ := R.exists_compact_hom_of_weight d h𝔱 hμ hx hcyc
  let ρ : Representation ℂ R.maximalCompact V :=
    (Units.coeHom _).comp (f.comp R.compactToUnits.rangeRestrict)
  have hc : Continuous ρ := Units.continuous_val.comp (hf.comp
    (R.isClosedEmbedding_compactToUnits.continuous.subtype_mk fun k => ⟨k, rfl⟩))
  refine ⟨ρ, R.isGKModule_of_compact_exp d ρ ?_ h𝔱 hc⟩
  intro k X hX hk
  change (f (R.compactToUnits.rangeRestrict k) : Module.End ℂ V) = _
  rw [show R.compactToUnits.rangeRestrict k =
    ⟨expUnit A X, expUnit_mem_of_mem_lieSubmodule R.isClosed_compactToUnits_range hX⟩ from
      Subtype.ext hk, he X hX]
  rfl

end Langlands.RealReductive.RealReductiveGroup
