import Langlands.Representation.CuspidalInduction.DoubleShift
/-! A single overlap with a fully invariant subspace detects the entire
isotypic part. Also valid for comparison with a different acting group. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
universe u v w z

namespace Carries
variable {G : Type u} [Group G] {H : Type v} [Group H]
    {V : Type w} [AddCommGroup V] [Module κ V]
    {W : Type z} [AddCommGroup W] [Module κ W]
    {π : Representation κ G V} {σ : Representation κ H W}
    {a : V ≃ₗ[κ] W} (h : Carries π σ a)

include h in
theorem full_inverse {Y : Submodule κ W} (p : Full σ Y) :
    Full π (Y.comap a.toLinearMap) := by
  constructor
  · intro g x hx
    obtain ⟨k,hk⟩ := h.fwd g
    change a (π g x) ∈ Y
    rw [hk]
    exact p.stable k _ hx
  intro T ht x hx
  have hw := p.all _ (h.symm.pull ht) (a x) hx
  change a (T (a.symm (a x))) ∈ Y at hw
  rwa [LinearEquiv.symm_apply_apply] at hw

end Carries

namespace Blocks
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : InvertibleProOrder κ G) {T X : S κ G} {Y : Submodule κ X}

include hG

theorem minimal (h : T.IsIrreducible) (p : Full X.representation Y)
    {v : X} (hit : v ∈ block T X) (hy : v ∈ Y) (ne : v ≠ 0) :
    block T X ≤ Y := by
  obtain ⟨r,hr,eq⟩ := p.compact hG X.isSmooth
  have exists_copy : ∃ f : T ⟶ X, ∃ t, r (hom f t) ≠ 0 := by
    by_contra! hn
    have kill : block T X ≤ r.ker := least fun f x => hn f x
    have hv : v ∈ r.range := by rwa [eq]
    exact ne ((hr.fixes hv).symm.trans (kill hit))
  obtain ⟨f,t,nz⟩ := exists_copy
  let i := f ≫ Components.arrow hr.equivariant
  have hi : Function.Injective (hom i) := by
    apply (_root_.Representation.IsIrreducible.injective_or_eq_zero (hom i)).resolve_right
    intro zero
    apply nz
    change hom i t = 0
    rw [zero]; rfl
  apply least
  intro g x
  obtain ⟨e,he⟩ := extend_map hG i hi g
  have mem : hom i x ∈ Y := by rw [← eq]; exact ⟨hom f x,rfl⟩
  rw [← he x]
  exact p.all (hom e).toLinearMap (fun l => (hom e).isIntertwining _ _ l) _ mem

theorem common {H : Type v} [Group H] [TopologicalSpace H] {B Z : S κ H}
    (h : T.IsIrreducible) (a : X ≃ₗ[κ] Z) (ha : Carries X.representation Z.representation a)
    {v : X} (hit : v ∈ block T X) (hy : a v ∈ block B Z) (ne : v ≠ 0) :
    block T X ≤ (block B Z).comap a.toLinearMap :=
  minimal hG h (ha.full_inverse (full B Z)) hit hy ne

end Blocks
end CuspidalInduction
