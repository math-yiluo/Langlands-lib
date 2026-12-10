import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.HarishChandraProduct

/-! # Closures of graphs of Harish-Chandra intertwiners -/

noncomputable section

open Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {π τ : FrechetRepresentation.{v, w} G}

local notation "P" => π.prod τ
local notation "Hπ" => harishChandraSpace R π
local notation "Hτ" => harishChandraSpace R τ
local notation "HP" => harishChandraSpace R P

variable (hπ : IsAdmissibleLC π.action R.maximalCompact)
  (hτ : IsAdmissibleLC τ.action R.maximalCompact)
  (A : harishChandraSpace R π →ₗ[ℂ] harishChandraSpace R τ)

private def harishChandraProductGraph : Submodule ℂ HP :=
  A.graph.map (harishChandraProdEquiv R hπ hτ).toLinearMap

/-- The closure, in the product representation, of the graph of a linear map
between Harish-Chandra spaces. -/
def harishChandraGraphClosure : Submodule ℂ (P).Space :=
  ((harishChandraProductGraph hπ hτ A).map (HP).subtype).topologicalClosure

variable {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
  {σ : Representation ℂ R.maximalCompact (harishChandraSpace R τ)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
  {dτ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R τ)}
  (hHCπ : IsHarishChandraModuleOf R π ρ dπ) (hHCτ : IsHarishChandraModuleOf R τ σ dτ)
  (hK : ∀ k x, A (ρ k x) = σ k (A x))

include hHCπ hHCτ hK in
private theorem harishChandraGraph_compact (k : R.maximalCompact) (z : HP)
    (hz : z ∈ harishChandraProductGraph hπ hτ A) :
    harishChandraKAction R P k z ∈ harishChandraProductGraph hπ hτ A := by
  obtain ⟨x, hx, rfl⟩ := hz
  refine ⟨Representation.prod ρ σ k x, ?_, harishChandraProdEquiv_compact R hπ hτ hHCπ hHCτ k x⟩
  change σ k x.2 = A (ρ k x.1)
  rw [(A.mem_graph_iff x).mp hx, hK]

variable (hL : ∀ X x, A (dπ X x) = dτ X (A x))

include hHCπ hHCτ hK hL in
/-- The graph closure of a Harish-Chandra intertwiner is group invariant. -/
theorem harishChandraGraphClosure_invariant (g : G) (z : (P).Space)
    (hz : z ∈ harishChandraGraphClosure hπ hτ A) :
    (P).action g z ∈ harishChandraGraphClosure hπ hτ A := by
  refine topologicalClosure_map_invariant (FrechetRepresentation.isAdmissibleLC_prod hπ hτ)
    (isHarishChandraModuleOf_harishChandra R P) (harishChandraProductGraph hπ hτ A)
    (harishChandraGraph_compact hπ hτ A hHCπ hHCτ hK) ?_ g z hz
  rintro X _ ⟨x, hx, rfl⟩
  refine ⟨gkProductLie dπ dτ X x, ?_, harishChandraProdEquiv_lie R hπ hτ hHCπ hHCτ X x⟩
  change dτ X x.2 = A (dπ X x.1)
  rw [(A.mem_graph_iff x).mp hx, hL]

include hHCπ hHCτ hK in
/-- On pairs of Harish-Chandra vectors, membership in the graph closure is
equivalent to membership in the original graph. -/
theorem mem_harishChandraGraphClosure_iff (x : Hπ) (y : Hτ) :
    ((x.val, y.val) : (P).Space) ∈ harishChandraGraphClosure hπ hτ A ↔ y = A x := by
  let e := harishChandraProdEquiv R hπ hτ
  change e (x, y) ∈ (harishChandraGraphClosure hπ hτ A).comap (HP).subtype ↔ _
  rw [harishChandraGraphClosure,
    topologicalClosure_map_comap_eq (FrechetRepresentation.isAdmissibleLC_prod hπ hτ)
      (isHarishChandraModuleOf_harishChandra R P) (harishChandraProductGraph hπ hτ A)
      (harishChandraGraph_compact hπ hτ A hHCπ hHCτ hK)]
  exact ⟨fun ⟨z, hz, he⟩ => (A.mem_graph_iff (x, y)).mp (e.injective he ▸ hz),
    fun hy => ⟨(x, y), (A.mem_graph_iff (x, y)).mpr hy, rfl⟩⟩

end Langlands.RealReductive
