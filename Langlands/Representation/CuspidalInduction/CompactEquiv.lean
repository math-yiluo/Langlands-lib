import Langlands.Representation.CuspidalInduction.FromGeometry

/-! Linear equivalences intertwining every compact subgroup.  Such an
equivalence need not intertwine the entire acting group. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G]
    {V : Type v} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {W : Type w} [AddCommGroup W] [Module κ W] {σ : Representation κ G W}
    {Y : Type z} [AddCommGroup Y] [Module κ Y] {τ : Representation κ G Y}

structure CompactEquiv (π : Representation κ G V) (σ : Representation κ G W) where
  lin : V ≃ₗ[κ] W
  acts : ∀ K : Subgroup G, IsCompact (K : Set G) → ∀ g ∈ K, ∀ v,
    lin (π g v) = σ g (lin v)

namespace CompactEquiv

def ofEquiv (a : π.Equiv σ) : CompactEquiv π σ :=
  ⟨a.toLinearEquiv,fun _ _ g _ => a.toIntertwiningMap.isIntertwining _ _ g⟩

def symm (a : CompactEquiv π σ) : CompactEquiv σ π := by
  refine ⟨a.lin.symm,?_⟩
  intro K c g hg w
  apply a.lin.injective
  rw [LinearEquiv.apply_symm_apply,a.acts K c g hg,LinearEquiv.apply_symm_apply]

def trans (a : CompactEquiv π σ) (b : CompactEquiv σ τ) : CompactEquiv π τ :=
  ⟨a.lin.trans b.lin,fun K c g hg v => by
    simp only [LinearEquiv.trans_apply,a.acts K c g hg,b.acts K c g hg]⟩

theorem occurs (a : CompactEquiv π σ) {K : Subgroup G} (c : IsCompact (K : Set G))
    (o : Occurs π K) : Occurs σ K := by
  obtain ⟨v,nv,hv⟩ := o
  refine ⟨a.lin v,fun e => nv (a.lin.map_eq_zero_iff.mp e),fun k => ?_⟩
  exact (a.acts K c k.val k.property v).symm.trans (congrArg a.lin (hv k))

theorem depth_eq (a : CompactEquiv π σ) {T : Type*} (K : T → ℝ≥0 → Subgroup G)
    (c : ∀ x r, IsCompact (K x r : Set G)) : depth π K = depth σ K := by
  apply congrArg sInf
  ext s
  exact exists_congr fun x => ⟨a.occurs (c x s),a.symm.occurs (c x s)⟩

theorem avg [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] (a : CompactEquiv π σ) (s : IsSmooth π) (t : IsSmooth σ)
    (K : CompactOpenData κ G) (v : V) : a.lin (K.avg s v) = K.avg t (a.lin v) := by
  rw [← OrbitGroup.onOpen s K,← OrbitGroup.onOpen t K]
  exact OrbitGroup.natural (OrbitGroup.ofCompact s K.H K.compact K.units)
    (OrbitGroup.ofCompact t K.H K.compact K.units) rfl a.lin.toLinearMap (a.acts K.H K.compact) v

end CompactEquiv
end CuspidalInduction
