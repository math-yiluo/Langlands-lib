import Langlands.Representation.CuspidalInduction.Statement
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Maps.Proper.Basic

/-! Attainment by closed projection from a compact parameter space.
This uses the lower inclusion of the two-sided comparison of filtration subgroups. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
universe u v w z
variable {G : Type u} [Group G] {X : Type v}
  {V : Type w} [AddCommGroup V] [Module κ V]
  {π : Representation κ G V}

theorem Occurs.of_le {H L : Subgroup G} (hv : Occurs π L) (h : H ≤ L) :
    Occurs π H := by
  obtain ⟨v, hn, hL⟩ := hv
  exact ⟨v, hn, fun g => hL ⟨g.val, h g.property⟩⟩

theorem Occurs.conjugate {H : Subgroup G} (hv : Occurs π H) (g : G) :
    Occurs π (H.map (MulAut.conj g).toMonoidHom) := by
  obtain ⟨v, hn, hH⟩ := hv
  refine ⟨π g v, ?_, ?_⟩
  · intro h
    apply hn
    simpa [← Module.End.mul_apply, ← map_mul] using congrArg (π g⁻¹) h
  · intro h
    obtain ⟨k, hk, eq⟩ := h.property
    change π h.val (π g v) = π g v
    rw [← eq]
    change π (g * k * g⁻¹) (π g v) = π g v
    have he : π k v = v := hH ⟨k,hk⟩
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
      Module.End.mul_apply, he]

/-- A fixed nonzero vector already occurs at some strict depth above a given point. -/
theorem nonempty_depths [TopologicalSpace G] [Nontrivial V]
    (hπ : IsSmooth π) {K : X → ℝ≥0 → Subgroup G} (x : X)
    (basis : (𝓝 (1 : G)).HasBasis (fun _ : ℝ≥0 => True) (fun s => (K x s : Set G))) :
    (depths π K).Nonempty := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨H,hH⟩ := hπ v
  obtain ⟨s,_,hs⟩ := basis.mem_iff.mp (H.isOpen.mem_nhds H.one_mem)
  exact ⟨s,x,Occurs.of_le (H := K x s) (L := H.toSubgroup) ⟨v,hv,hH⟩ hs⟩

/-- The incidence set is closed although the witnessing vector need not converge. -/
theorem closed_occurrence [TopologicalSpace X] {K : X → ℝ≥0 → Subgroup G}
    (nearby : ∀ p : X × ℝ≥0, ∀ᶠ q : X × ℝ≥0 in 𝓝 p, K p.1 p.2 ≤ K q.1 q.2) :
    IsClosed {p : X × ℝ≥0 | Occurs π (K p.1 p.2)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  exact (nearby p).mono fun _ hq ho => hp (Occurs.of_le ho hq)

/-- The compact space C may be a closed alcove in a single apartment.
The comparison need only hold along its parametrization. -/
theorem depth_attained [MulAction G X]
    {C : Type z} [TopologicalSpace C] [CompactSpace C]
    {K : X → ℝ≥0 → Subgroup G} (chart : C → X)
    (meets : ∀ x : X, ∃ (g : G) (c : C), g • x = chart c)
    (equiv : ∀ (g : G) (x : X) (s : ℝ≥0),
      K (g • x) s = (K x s).map (MulAut.conj g).toMonoidHom)
    (nearby : ∀ p : C × ℝ≥0, ∀ᶠ q : C × ℝ≥0 in 𝓝 p,
      K (chart p.1) p.2 ≤ K (chart q.1) q.2)
    (hne : (depths π K).Nonempty) :
    IsLeast (depths π K) (depth π K) := by
  let S := {p : C × ℝ≥0 | Occurs π (K (chart p.1) p.2)}
  have hc : IsClosed S :=
    closed_occurrence (π := π) (K := fun c => K (chart c)) nearby
  have heq : Prod.snd '' S = depths π K := by
    ext s
    constructor
    · rintro ⟨⟨c,t⟩,hc',rfl⟩
      exact ⟨chart c,hc'⟩
    · rintro ⟨x,hx⟩
      obtain ⟨g,c,hg⟩ := meets x
      refine ⟨(c,s),?_,rfl⟩
      change Occurs π (K (chart c) s)
      rw [← hg,equiv]
      exact hx.conjugate g
  have closed : IsClosed (depths π K) := heq ▸ isClosedMap_snd_of_compactSpace S hc
  exact closed.isLeast_csInf hne ⟨0, fun _ _ => bot_le⟩

end CuspidalInduction
