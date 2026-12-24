import Langlands.Endoscopy.GeometricTransfer.ArchStageTopology
import Langlands.Geometry.Manifold.SmoothGroupUniformLimit
import Mathlib.Topology.Algebra.UniformConvergence

/-! # Completeness of fixed support stages on Lie groups -/

noncomputable section
open Langlands.Archimedean Langlands.Geometry.Manifold Filter Set TopologicalSpace
open scoped Topology Manifold ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {B : Type*} [TopologicalSpace B] {p : G → B}

local notation "I" => 𝓘(ℝ, E)
local notation "𝔤" => GroupLieAlgebra I G

namespace Space
variable (V : ArchTest.Space 𝓘(ℝ, E) G p) (K : Compacts B)

/-- Smooth functions with the required support bound that lie in the
pointwise closure of the test subspace belong to that subspace. -/
def ClosedOnStage (K : Compacts B) : Prop :=
  ∀ f : G → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ f → tsupport f ⊆ p ⁻¹' (K : Set B) →
    f ∈ closure (V.tests : Set (G → ℂ)) → f ∈ V.tests

variable [LocallyCompactSpace G]

theorem smooth_limit {l : Filter (V.stage K)} [l.NeBot] {g : List 𝔤 → C(G, ℂ)}
    (h : Tendsto (V.coordinates K) l (𝓝 g)) :
    (∀ w, ContMDiff I 𝓘(ℝ, ℂ) ∞ (g w : G → ℂ)) ∧
      ∀ w X, leftRegularDirectionalValue I X (g w) = (g (X :: w) : G → ℂ) := by
  let _ := topologicalGroup_of_lieGroup I ∞ (G := G)
  let F (f : V.stage K) (w : List 𝔤) : G → ℂ := (V.coordinates K f w) ∘ Inv.inv
  let H (w : List 𝔤) : G → ℂ := (g w) ∘ Inv.inv
  have hs (f : V.stage K) (w : List 𝔤) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (F f w) :=
    (show ContMDiff I 𝓘(ℝ, ℂ) ∞ (V.coordinates K f w : G → ℂ)
      from (word I w (V.smoothMap f.val)).property).comp (contMDiff_inv I ∞)
  have hd (f : V.stage K) (w : List 𝔤) (X : 𝔤) :
      groupDirectionalValue I X (F f w) = F f (X :: w) := by
    funext x
    change groupDirectionalValue I X (F f w) x =
      groupDirectionalValue I X (F f w) (x⁻¹)⁻¹
    rw [inv_inv]
  have ht (w : List 𝔤) : TendstoLocallyUniformly (fun f => F f w) (H w) l :=
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
      (tendsto_pi_nhds.mp h w)).comp Inv.inv continuous_inv
  obtain ⟨hc, he⟩ := contMDiff_of_tendstoLocallyUniformly_invariantDerivatives
    (f := F) (g := H) List.cons hs hd ht
  constructor
  · intro w
    have hw : H w ∘ Inv.inv = (g w : G → ℂ) := by ext x; simp [H]
    exact hw ▸ (hc w).comp (contMDiff_inv I ∞)
  · intro w X
    funext x
    change groupDirectionalValue I X (H w) x⁻¹ = g (X :: w) x
    rw [he]
    simp [H]

variable [T2Space B]

theorem isClosed_coordinates (hp : Continuous p) (hc : V.ClosedOnStage K) :
    IsClosed (range (V.coordinates K)) := by
  apply isClosed_of_closure_subset
  intro g hg
  let l := comap (V.coordinates K) (𝓝 g)
  have : l.NeBot := comap_neBot_iff_frequently.mpr (mem_closure_iff_frequently.mp hg)
  have h : Tendsto (V.coordinates K) l (𝓝 g) := tendsto_comap
  obtain ⟨hs, hd⟩ := V.smooth_limit K h
  have he (x : G) : Tendsto (fun f : V.stage K => f.val.val x) l (𝓝 (g [] x)) :=
    ((continuous_eval_const x).tendsto (g [])).comp (tendsto_pi_nhds.mp h [])
  have hK : tsupport (g [] : G → ℂ) ⊆ p ⁻¹' (K : Set B) := by
    apply closure_minimal _ (K.isCompact.isClosed.preimage hp)
    intro x hx
    by_contra hn
    apply hx
    exact tendsto_nhds_unique (he x) (tendsto_const_nhds.congr fun f =>
      (image_eq_zero_of_notMem_tsupport (f := f.val.val) fun h' => hn (f.property h')).symm)
  have hg' : (g [] : G → ℂ) ∈ closure (V.tests : Set (G → ℂ)) :=
    mem_closure_of_tendsto (tendsto_pi_nhds.mpr he) (Eventually.of_forall fun f => f.val.property)
  let f : V.stage K := ⟨⟨g [], hc _ (hs []) hK hg'⟩, hK⟩
  refine ⟨f, ?_⟩
  funext w
  induction w with
  | nil => rfl
  | cons X w ih =>
    apply ContinuousMap.ext
    intro x
    change leftRegularDirectionalValue I X (V.coordinates K f w) x = g (X :: w) x
    rw [ih, hd]

theorem stage_complete (hp : Continuous p) (hc : V.ClosedOnStage K) :
    @CompleteSpace (V.stage K) (V.stageUniform K) := by
  let _ := V.stageUniform K
  let _ := V.stageTopology K
  let _ := V.stage_add K
  let j : C(G, ℂ) →+ UniformOnFun G ℂ {s | IsCompact s} :=
    ⟨⟨ContinuousMap.toUniformOnFunIsCompact, rfl⟩, fun _ _ => rfl⟩
  let _ : IsUniformAddGroup C(G, ℂ) :=
    IsUniformInducing.isUniformAddGroup j
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformInducing
  have hm : IsUniformInducing (V.coordinates K) :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := V.coordinates K)
      ⟨V.stageTopology_eq K⟩
  exact hm.completeSpace (V.isClosed_coordinates K hp hc).isComplete

end Space

variable (E G) [LocallyCompactSpace G]

theorem source_complete [T2Space G] (K : Compacts G) :
    @CompleteSpace ((source I G).stage K) ((source I G).stageUniform K) := by
  apply (source I G).stage_complete K continuous_id
  intro f hf hs _
  exact ⟨hf, K.isCompact.of_isClosed_subset (isClosed_tsupport _) hs⟩

variable {G}

theorem auxiliary_complete [T2Space B] {C : Type*} [Group C] (i : C →* G) (χ : C →* ℂˣ)
    (hp : Continuous p) (K : Compacts B) :
    @CompleteSpace ((auxiliary I p i χ).stage K) ((auxiliary I p i χ).stageUniform K) := by
  apply (auxiliary I p i χ).stage_complete K hp
  intro f hf hs hcl
  refine ⟨hf, ⟨K, hs⟩, fun c x => ?_⟩
  exact closure_minimal (s := ((auxiliary I p i χ).tests : Set (G → ℂ)))
    (t := {g | g (i c * x) = (χ c : ℂ)⁻¹ * g x})
    (fun _ hg => hg.2.2 c x)
    (isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply x))) hcl

end Langlands.Endoscopy.GeometricTransfer.ArchTest
