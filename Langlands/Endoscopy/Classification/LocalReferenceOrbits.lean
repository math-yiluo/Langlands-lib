import Langlands.Endoscopy.Classification.LocalAubertReference
import Langlands.Endoscopy.Classification.OrderedLifting

/-! # Generation of comparison tests by ordered orbital transfer -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet HarmonicAnalysis
open scoped Classical
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I}

/-- A connected test can be replaced by one admitting a principal
preimage with the same values on the specified orbital rows. -/
def Side.PrincipalRows {M : Multiset B.C.Block} (d : B.Side x M)
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) {I : Type*} (row : I → (B.group d.key).ConjugacyRow) :
    Prop :=
  ∀ t, ∃ q, d.PrincipalImage D q ∧ ∀ δ,
    (B.group d.key).orbital (row δ) (d.atKey rfl q).val =
      (B.group d.key).orbital (row δ) (d.atKey rfl t).val

namespace Transfers.OrderedCuts
variable (Y : OrderedCuts D x s)

/-- Smooth transfer on the indicated component, decomposition of the
attained product image and principal transfer on each list of orbital rows. -/
structure ReferenceTransfer : Prop where
  realizes : Y.Realizes
  transfer : ∀ f, B.S.Support (B.P x) s f →
    ∃ k ∈ connectedProducts D x s, Y.groupOrbits.Matches f k
  pure : Y.PureImage
  pos : (D.choice x s).pos.PrincipalRows D Y.groupOrbits.pos
  neg : (D.choice x s).neg.PrincipalRows D Y.groupOrbits.neg

variable {Y}

theorem ReferenceTransfer.common (H : Y.ReferenceTransfer) {f : B.S.Test (B.P x).group}
    (hf : B.S.Support (B.P x) s f) (t : (D.E x s).Tests)
    (hm : Y.groupOrbits.Matches f (pair t)) : D.OverlapTest x s f := by
  obtain ⟨p,hp,ep⟩ := H.pos t.1
  obtain ⟨q,hq,eq⟩ := H.neg t.2
  refine ⟨hf, ⟨p,q⟩, (H.realizes f hf _).mpr ?_, hp, hq⟩
  intro δ
  rw [hm δ]
  unfold LocalGroup.OrderedOrbits.target pair
  rw [Distribution.tensor_apply_tensor, Distribution.tensor_apply_tensor]
  exact congrArg₂ (· * ·) (ep δ).symm (eq δ).symm

private def zeroTest (B : PacketTable.{u,v,w,i,g,r,o} K) (G : B.C.G) :
    B.S.ConnectedTest G := ⟨0, fun _ _ => rfl⟩

private theorem zero_left :
    left (D := D) (x := x) (s := s) (zeroTest B _, zeroTest B _) = 0 := by
  have aux {G H : B.C.G} (e : G = H) :
      (e ▸ zeroTest B G : B.S.ConnectedTest H) = zeroTest B H := by
    subst H
    rfl
  exact congrArg Subtype.val (aux (congrArg ECR.Parameter.group (D.choice x s).pos.eq.symm))

theorem ReferenceTransfer.kernel (H : Y.ReferenceTransfer)
    {f : B.S.Test (B.P x).group} (hf : B.S.Support (B.P x) s f)
    (hz : ∀ δ, (B.group x).orbital (Y.groupOrbits.source δ) f = 0) :
    D.OverlapTest x s f := by
  apply H.common hf (zeroTest B _, zeroTest B _)
  intro δ
  rw [hz δ, LocalGroup.OrderedOrbits.target, pair, Distribution.tensor_apply_tensor,
    zero_left, map_zero, zero_mul]

private def supported (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (s : A (B.P x).I) :
    Submodule ℂ (SchwartzBruhat (B.group x).X) where
  carrier := {f | B.S.Support (B.P x) s f}
  zero_mem' := fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg e
    constructor
    · intro hs z hz
      exact (congrArg₂ (· + ·) ((hf e).1 hs z hz) ((hg e).1 hs z hz)).trans (add_zero _)
    · intro hs z hz
      exact (congrArg₂ (· + ·) ((hf e).2 hs z hz) ((hg e).2 hs z hz)).trans (add_zero _)
  smul_mem' := by
    intro c f hf e
    constructor
    · intro hs z hz
      exact (congrArg (c • ·) ((hf e).1 hs z hz)).trans (smul_zero _)
    · intro hs z hz
      exact (congrArg (c • ·) ((hf e).2 hs z hz)).trans (smul_zero _)

private def generators (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I) :
    Submodule ℂ (SchwartzBruhat (B.group x).X) :=
  Submodule.span ℂ {f | D.OverlapTest x s f}

/-- Lift a linear combination of attained tensors to a linear combination
of common tests. No linear choices of matching functions are needed. -/
private theorem lift_image (H : Y.ReferenceTransfer) (k : ProductTest D x s)
    (hk : k ∈ connectedProducts D x s) (hi : Y.InImage k) :
    ∃ g ∈ generators D x s, Y.groupOrbits.Matches g k := by
  have hspan := H.pure k hk hi
  clear hk hi
  induction hspan using Submodule.span_induction with
  | mem k h =>
    obtain ⟨⟨t,rfl⟩,f,hf,hm⟩ := h
    exact ⟨f, Submodule.subset_span (H.common hf t hm), hm⟩
  | zero =>
    refine ⟨0, Submodule.zero_mem _, fun δ => ?_⟩
    rw [map_zero, map_zero]
  | add k l _ _ hk hl =>
    obtain ⟨f,hf,ef⟩ := hk
    obtain ⟨g,hg,eg⟩ := hl
    refine ⟨f + g, Submodule.add_mem _ hf hg, fun δ => ?_⟩
    rw [map_add, map_add, ef δ, eg δ]
  | smul c k _ hk =>
    obtain ⟨f,hf,ef⟩ := hk
    refine ⟨c • f, Submodule.smul_mem _ _ hf, fun δ => ?_⟩
    rw [map_smul, map_smul, ef δ]

/-- The orbital transfer hypotheses give generation already on the
source test space, before evaluation on any characters. -/
theorem ReferenceTransfer.generates (H : Y.ReferenceTransfer) (f : B.S.Test (B.P x).group)
    (hf : B.S.Support (B.P x) s f) :
    f ∈ Submodule.span ℂ {g : SchwartzBruhat (B.group x).X | D.OverlapTest x s g} := by
  obtain ⟨k,hk,hm⟩ := H.transfer f hf
  obtain ⟨g,hg,eg⟩ := lift_image H k hk ⟨f,hf,hm⟩
  have le : generators D x s ≤ supported B x s := Submodule.span_le.mpr fun _ h => h.1
  have hfg : B.S.Support (B.P x) s (f - g) := (supported B x s).sub_mem hf (le hg)
  have hz : D.OverlapTest x s (f - g) := H.kernel hfg fun δ => by
    rw [map_sub, hm δ, eg δ, sub_self]
  exact (sub_add_cancel f g) ▸ (generators D x s).add_mem (Submodule.subset_span hz) hg

end Transfers.OrderedCuts

namespace Transfers

theorem spansSupport_of_orbits
    (ho : ∀ s, ∃ Y : OrderedCuts D x s, Y.ReferenceTransfer) :
    B.S.SpansSupport (B.P x) (D.OverlapTest x) := by
  intro s f hf
  obtain ⟨Y,hY⟩ := ho s
  let ev : SchwartzBruhat (B.group x).X →ₗ[ℂ] (B.S.Irr (B.P x).group → ℂ) :=
    LinearMap.pi (fun π => (B.group x).theta π)
  have h := Submodule.mem_map_of_mem (f := ev) (hY.generates f hf)
  rw [Submodule.map_span] at h
  exact h

theorem referenceTests_of_orbits {n : ℕ}
    (ho : ∀ y : Key K, y.G.degree ≤ n → y.G.CoTempered y.ψ → y.G.Tempered y.ψ →
      ∀ s, ∃ Y : OrderedCuts D y s, Y.ReferenceTransfer)
    (ha : ∀ y : Key K, y.G.degree ≤ n → y.G.CoTempered y.ψ → y.G.Tempered y.ψ →
      B.C.kind (B.P y).group = .evenO →
      ∃ t : B.S.DetTwist (B.P y).group, Nonempty (B.Action y t)) :
    D.ReferenceTests n := fun y h c ht =>
  ⟨spansSupport_of_orbits (ho y h c ht), ha y h c ht⟩

end Transfers
end Langlands.Endoscopy.Classification.PacketTable
