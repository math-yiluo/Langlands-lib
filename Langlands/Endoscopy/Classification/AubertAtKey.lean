import Langlands.Endoscopy.Classification.LocalAubertOverlap

/-! # Aubert character identities at one key and its ordered factors -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace AubertRow
variable {R : InfinitesimalData.{u,v,w,l} B.C} (X : B.AubertRow R x) (J : B.Duality)

/-- Transfer the coefficient law from the constructed packet to the table.
This only requires the source sign and virtual identities at this key. -/
theorem prescribed_of_assignment (ha : X.Assigned J) (hs : X.Star J) (hv : X.Virtual J) :
    X.Prescribed J := by
  obtain ⟨e,label,weight⟩ := ha
  refine ⟨e,label,fun j s => ?_⟩
  have correction : (X.data J hs hv).correction s =
      R.beta (B.P x).blocks / (R.beta ((B.P x).plus s) * R.beta ((B.P x).minus s)) := by
    have nonzero (M : Multiset B.C.Block) : R.beta M ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [eq_div_iff (mul_ne_zero (nonzero _) (nonzero _)), ← X.correction_mul J hs hv,
      ← mul_assoc, X.correction_mul_self J hs hv, one_mul]
  rw [← correction]
  exact weight j ((B.P x).family.centralRelations.mkQ s)

theorem free_of_assignment (ha : X.Assigned J) (hf : (B.packet X.swap.original).MultiplicityFree) :
    (B.packet x).MultiplicityFree := by
  obtain ⟨e,label,_⟩ := ha
  intro b c eq
  obtain ⟨j,rfl⟩ := e.surjective b
  obtain ⟨k,rfl⟩ := e.surjective c
  exact congrArg e (X.packet_free J hf ((label j).symm.trans (eq.trans (label k))))

end AubertRow

namespace AubertFamily
variable {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n) (D : B.Transfers.{u,v,w,i,g,r,o,a})

/-- Compare the actual connected packet of one prescribed side to its
virtual sum, with the sign evaluated on the untwisted blocks. -/
def SideIdentity {M : Multiset B.C.Block} (d : B.Side x M)
    (hd : d.key.G.degree ≤ n ∧ d.key.G.CoTempered d.key.ψ) : Prop :=
  ∀ t : B.S.ConnectedTest d.factor.param.group,
    B.S.connectedValue d.factor.param (d.eq ▸ B.packet d.key) t = U.R.beta M * U.sideSum d hd t

private theorem side_cast {y : Key K} (hy : y.G.degree ≤ n ∧ y.G.CoTempered y.ψ)
    {Q : ECR.Parameter.{u,v,w,i} B.C} (eq : B.P y = Q)
    (a : (U.source y hy.1 hy.2).Assigned U.J) (s : (U.source y hy.1 hy.2).Star U.J)
    (v : (U.source y hy.1 hy.2).Virtual U.J) (t : B.S.ConnectedTest Q.group) :
    B.S.connectedValue Q (eq ▸ B.packet y) t = U.R.beta (B.P y).blocks *
      (U.source y hy.1 hy.2).sum U.J 0
        ((show Q.group = (B.P y).group from congrArg ECR.Parameter.group eq.symm) ▸ t.val) := by
  subst eq
  exact (U.source y hy.1 hy.2).connectedValue_eq U.J a s v t

/-- A single side only needs its own assignment and the two sign
calculations there and at the ambient key. -/
theorem sideIdentity {M : Multiset B.C.Block} (d : B.Side x M)
    (hd : d.key.G.degree ≤ n ∧ d.key.G.CoTempered d.key.ψ)
    (hx : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    (sx : (U.source x hx c).Star U.J) (vx : (U.source x hx c).Virtual U.J)
    (a : (U.source d.key hd.1 hd.2).Assigned U.J) (s : (U.source d.key hd.1 hd.2).Star U.J)
    (v : (U.source d.key hd.1 hd.2).Virtual U.J) : U.SideIdentity d hd := by
  have sign : U.R.beta (B.P d.key).blocks = U.R.beta M := by
    rw [d.eq]
    exact (U.source x hx c).beta_factor U.J sx vx _
  intro t
  rw [← sign]
  exact U.side_cast hd d.eq a s v t

/-- Only the two connected packet identities selected at each split of
this key enter the second character relation. -/
theorem character_at (hx : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ) (present : B.Presents x)
    (assign : (U.source x hx c).Assigned U.J) (star : (U.source x hx c).Star U.J)
    (virt : (U.source x hx c).Virtual U.J) {T : Twisted D x}
    (principal : U.Principal D x hx c T) (norm : U.Normalized D x T)
    {cl : Closed (n := n) D x} (ordered : U.Endoscopic D x hx c cl)
    (sides : ∀ s, U.SideIdentity (D.choice x s).pos (cl s).1 ∧
      U.SideIdentity (D.choice x s).neg (cl s).2) :
    B.Paired x ∧ D.ECR1 x ∧ D.ECR2 x := by
  let X := U.source x hx c
  refine ⟨⟨present,fun _ _ => character_sign _ _⟩,?_,?_⟩
  · intro f t m
    rw [X.connectedValue_eq U.J assign star virt, norm f, principal f t m]
  · intro s f hf t m
    refine (congrArg₂ (· * ·) ((sides s).1 t.1) ((sides s).2 t.2)).trans ?_
    rw [X.distribution_eq U.J assign star virt s f hf, X.correction_mul U.J star virt,
      ordered s f hf t m, mul_mul_mul_comm]

/-- Use a family-wide assignment and sign computations when available.
Only multiplicity one at the swapped key is required of the tempered input. -/
theorem at_key (hx : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ) (present : B.Presents x)
    (free : (B.packet (U.source x hx c).swap.original).MultiplicityFree)
    (ha : U.Assigned) (hs : U.Star) (hv : U.Virtual) {T : Twisted D x}
    (principal : U.Principal D x hx c T) (norm : U.Normalized D x T)
    {cl : Closed (n := n) D x} (ordered : U.Endoscopic D x hx c cl) :
    (U.source x hx c).Prescribed U.J ∧ (B.Paired x ∧ D.ECR1 x ∧ D.ECR2 x) ∧
      (B.packet x).MultiplicityFree := by
  let X := U.source x hx c
  refine ⟨X.prescribed_of_assignment U.J (ha x hx c) (hs x hx c) (hv x hx c),
    U.character_at D hx c present (ha x hx c) (hs x hx c) (hv x hx c) principal norm ordered ?_,
    X.free_of_assignment U.J (ha x hx c) free⟩
  intro s
  exact ⟨U.sideIdentity _ _ hx c (hs x hx c) (hv x hx c) (ha _ _ _) (hs _ _ _) (hv _ _ _),
    U.sideIdentity _ _ hx c (hs x hx c) (hv x hx c) (ha _ _ _) (hs _ _ _) (hv _ _ _)⟩

end AubertFamily
end Langlands.Endoscopy.Classification.PacketTable
