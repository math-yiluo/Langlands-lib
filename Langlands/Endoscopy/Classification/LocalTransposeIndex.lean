import Langlands.Endoscopy.Classification.LocalAubertTranspose
import Langlands.Endoscopy.Classification.LocalIndex

/-! # Changing the normalization of matching sums -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet HarmonicAnalysis
universe u v w i g r o a l t

namespace MatchingSum
variable {T : Type t} {P Q : T → Prop}

/-- Change test coordinates without changing any coefficients. -/
def congrTests (e : T ≃ T) (h : ∀ p, Q (e p) ↔ P p) : MatchingSum P ≃ MatchingSum Q where
  toFun F := ⟨F.count, fun k => e (F.test k), F.coeff, fun k => (h _).mpr (F.condition k)⟩
  invFun F := ⟨F.count, fun k => e.symm (F.test k), F.coeff, fun k =>
    (h _).mp (by rw [e.apply_symm_apply]; exact F.condition k)⟩
  left_inv := by rintro ⟨n,p,c,hp⟩; simp
  right_inv := by rintro ⟨n,p,c,hp⟩; simp

theorem eval_congrTests (e : T ≃ T) (h : ∀ p, Q (e p) ↔ P p)
    (F : MatchingSum P) (f : T → ℂ) (z : ℂ) (hf : ∀ p, f (e p) = z * f p) :
    (congrTests e h F).eval f = z * F.eval f := by
  change (∑ k, F.coeff k * f (e (F.test k))) = z * ∑ k, F.coeff k * f (F.test k)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [hf, mul_left_comm]

end MatchingSum

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

private theorem nz (H : B.C.G) : B.correction H ≠ 0 := by
  unfold correction
  split <;> norm_num

private def rescale (H : B.C.G) {z : ℂ} (hz : z ≠ 0) :
    B.S.ConnectedTest H ≃ B.S.ConnectedTest H where
  toFun := B.scale H z
  invFun := B.scale H z⁻¹
  left_inv f := by
    apply Subtype.ext
    change z⁻¹ • (z • (f.val : SchwartzBruhat (B.Y.group H).X)) = f.val
    rw [smul_smul, inv_mul_cancel₀ hz, one_smul]
  right_inv f := by
    apply Subtype.ext
    change z • (z⁻¹ • (f.val : SchwartzBruhat (B.Y.group H).X)) = f.val
    rw [smul_smul, mul_inv_cancel₀ hz, one_smul]

private theorem scale_cast {G H : B.C.G} (e : G = H) (z : ℂ) (f : B.S.ConnectedTest G) :
    (e ▸ B.scale G z f : B.S.ConnectedTest H) = B.scale H z (e ▸ f) := by
  subst H
  rfl

theorem Side.atKey_scale {M : Multiset B.C.Block} (d : B.Side x M) {y : Key K}
    (e : d.key = y) (z : ℂ) (f : B.S.ConnectedTest d.factor.param.group) :
    d.atKey e (B.scale _ z f) = B.scale _ z (d.atKey e f) :=
  scale_cast (congrArg ECR.Parameter.group (d.eq.symm.trans (congrArg B.P e))) z f

namespace Transfers
variable (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)

/-- The GL test stays fixed while the connected test absorbs the inverse correction. -/
def principalSums : MatchingSum (D.row.PrincipalMatch x) ≃ MatchingSum (D.PrincipalMatch x) :=
  MatchingSum.congrTests ((Equiv.refl _).prodCongr
    (rescale _ (inv_ne_zero (nz (B := B) (B.P x).group)))) (fun _ => Iff.rfl)

variable (s : A (B.P x).I)

abbrev ratio : ℂ :=
  B.tensorRatio (B.P x).group (D.choice x s).pos.factor.param.group
    (D.choice x s).neg.factor.param.group

private theorem ratio_ne : D.ratio x s ≠ 0 :=
  div_ne_zero (nz _) (mul_ne_zero (nz _) (nz _))

/-- Place the tensor correction on the positive test, keeping the order of factors. -/
def splitChart : (D.row.E x s).Tests ≃ (D.E x s).Tests :=
  (rescale _ (D.ratio_ne x s)).prodCongr (Equiv.refl _)

theorem splitChart_matches (f : B.S.Test (B.P x).group) (p : (D.E x s).Tests) :
    (D.E x s).Matches f (D.splitChart x s p) ↔ (D.row.E x s).Matches f p := by
  let E := D.E x s
  let G := (B.P x).group
  let H := E.split.pos.param.group
  let J := E.split.neg.param.group
  let z := D.ratio x s
  have ht : B.S.tensor (B.scale H z p.1) p.2 = z • B.S.tensor p.1 p.2 :=
    funext fun y => mul_assoc z (p.1.val.val y.1) (p.2.val.val y.2)
  change D.transfer.matching G H J E.xi f (B.S.tensor (B.scale H z p.1) p.2) ↔
    D.transfer.matching G H J E.xi f (z • B.S.tensor p.1 p.2)
  rw [ht]

/-- Reindex finite presentations of the split transfer. -/
def splitSums : MatchingSum (D.row.SplitMatch x s) ≃ MatchingSum (D.SplitMatch x s) :=
  MatchingSum.congrTests ((Equiv.refl _).prodCongr (D.splitChart x s))
    (fun p => and_congr Iff.rfl (D.splitChart_matches x s p.1 p.2))

end Transfers

namespace AubertRow
variable {R : InfinitesimalData.{u,v,w,l} B.C} (X : B.AubertRow R x)

theorem oldTrace_scale (j : X.swap.old.Occ) (z : ℂ)
    (f : B.S.ConnectedTest (B.P X.swap.original).group) :
    X.oldTrace j (B.scale _ z f).val = z * X.oldTrace j f.val :=
  map_smul ((B.group X.swap.original).theta ((B.packet X.swap.original).label j)) z
    (f.val : SchwartzBruhat (B.group X.swap.original).X)

theorem virtualTrace_scale {J : B.Duality} (hv : X.Virtual J) (j : X.swap.old.Occ) (z : ℂ)
    (f : B.S.ConnectedTest (B.P x).group) :
    X.virtualTrace J j 0 (B.scale _ z f).val = z * X.virtualTrace J j 0 f.val := by
  have hs (p : B.S.ConnectedTest (B.P x).group) : B.S.Support (B.P x) 0 p.val :=
    fun _ => ⟨fun _ => p.property, fun h => (h (B.P x).family.plus.zero_mem).elim⟩
  have ht (π : B.S.Irr (B.P x).group) :
      B.S.theta _ π (B.scale _ z f).val = z * B.S.theta _ π f.val :=
    map_smul ((B.group x).theta π) z (f.val : SchwartzBruhat (B.group x).X)
  unfold virtualTrace
  rw [hv _ _ _ (hs _), hv _ _ _ (hs f), ht, mul_left_comm]

end AubertRow

namespace AubertFamily
variable {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)

private theorem same_group {x y : Key K} (e : x.G = y.G) :
    (B.P x).group = (B.P y).group :=
  B.unique (by rw [B.group_eq, B.group_eq, e])

/-- The transpose for the principal embedding is independent of the test normalization. -/
theorem principalTranspose_row (hv : U.Virtual) (T : Twisted D x) :
    U.PrincipalTranspose D.row x h c T ↔ U.PrincipalTranspose D x h c T := by
  let X := U.source x h c
  let y := X.swap.original
  let z := (B.correction (B.P x).group)⁻¹
  have hz : z ≠ 0 := inv_ne_zero (nz _)
  have eq : (B.correction (B.P y).group)⁻¹ = z := by
    rw [same_group (B := B) (x := y) (y := x) rfl]
  refine forall_congr' fun f => (rescale _ hz).forall_congr fun p => ?_
  refine imp_congr_right fun _ => (D.principalSums y).exists_congr fun F => ?_
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  have he : (D.principalSums y F).eval (fun t => X.oldTrace j t.2.val) =
      z * F.eval (fun t => X.oldTrace j t.2.val) := by
    apply MatchingSum.eval_congrTests
    intro t
    exact (X.oldTrace_scale j _ t.2).trans (by rw [eq])
  change X.virtualTrace U.J j 0 p.val = F.eval (fun t => X.oldTrace j t.2.val) ↔
    X.virtualTrace U.J j 0 (B.scale _ z p).val =
      (D.principalSums y F).eval (fun t => X.oldTrace j t.2.val)
  rw [X.virtualTrace_scale (hv x h c), he, mul_right_inj' hz]

variable (cl : Closed (n := n) D x) (s : A (B.P x).I)

/-- The old representative, the keys of both factors and the twists are unchanged. -/
def alignmentRow : U.Alignment D.row x h c cl s ≃ U.Alignment D x h c cl s where
  toFun m := ⟨m.rep, m.quotient, m.pos, m.neg, m.posTwist, m.negTwist⟩
  invFun m := ⟨m.rep, m.quotient, m.pos, m.neg, m.posTwist, m.negTwist⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem side_group {x y : Key K} {P Q : Multiset B.C.Block}
    {a : B.Side x P} {b : B.Side y Q} (e : a.key.G = b.key.G) :
    a.factor.param.group = b.factor.param.group := by
  rw [← a.eq, ← b.eq]
  exact same_group e

theorem Alignment.ratio_eq {U : B.AubertFamily.{u,v,w,i,g,r,o,l} n}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K} {h : x.G.degree ≤ n}
    {c : x.G.CoTempered x.ψ} {cl : Closed (n := n) D x} {s : A (B.P x).I}
    (m : U.Alignment D x h c cl s) :
    D.ratio (U.source x h c).swap.original m.rep = D.ratio x s := by
  let d := D.choice x s
  let y := (U.source x h c).swap.original
  let b := D.choice y m.rep
  have hg : (B.P y).group = (B.P x).group := same_group rfl
  have hpos := congrArg Key.G m.pos
  have hneg := congrArg Key.G m.neg
  have hp : b.pos.factor.param.group = d.pos.factor.param.group :=
    side_group (a := b.pos) (b := d.pos) hpos
  have hn : b.neg.factor.param.group = d.neg.factor.param.group :=
    side_group (a := b.neg) (b := d.neg) hneg
  change B.tensorRatio (B.P y).group b.pos.factor.param.group b.neg.factor.param.group = _
  rw [hg, hp, hn]

private theorem product_rescaled {x x' z z' : ℂ} (y : ℂ) (e : z' = z)
    (hx : x' = z' * x) : x' * y = z * (x * y) := by rw [hx, e, mul_assoc]

private theorem product_iff {x x' v v' z : ℂ} (y : ℂ) (hz : z ≠ 0)
    (hx : x' = z * x) (hv : v' = z * v) : x * y = v ↔ x' * y = v' := by
  rw [hx, mul_assoc, hv, mul_right_inj' hz]

/-- Transport split transposition through the same rescaling on both sides. -/
theorem endoscopicTranspose_row (hv : U.Virtual) :
    U.EndoscopicTranspose D.row x h c cl ↔ U.EndoscopicTranspose D x h c cl := by
  let X := U.source x h c
  let y := X.swap.original
  refine forall_congr' fun s => (U.alignmentRow D x h c cl s).exists_congr fun m => ?_
  let a := U.alignmentRow D x h c cl s m
  let d := D.choice x s
  let b := D.choice y a.rep
  let Y := U.source d.pos.key (cl s).1.1 (cl s).1.2
  let Z := U.source d.neg.key (cl s).2.1 (cl s).2.2
  let z := D.ratio x s
  have hz : z ≠ 0 := D.ratio_ne x s
  refine forall_congr' fun f => forall_congr' fun _ =>
    (D.splitChart x s).forall_congr fun p => ?_
  refine imp_congr (D.splitChart_matches x s f p).symm ?_
  refine (D.splitSums y a.rep).exists_congr fun F =>
    and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun k => ?_)
  let φ := fun t : D.SplitTests y a.rep =>
    Y.oldTrace j (b.pos.atKey a.pos t.2.1).val * Z.oldTrace k (b.neg.atKey a.neg t.2.2).val
  have he : (D.splitSums y a.rep F).eval φ = z * F.eval φ := by
    apply MatchingSum.eval_congrTests
    intro t
    have eq := congrArg (fun f : B.S.ConnectedTest (B.P Y.swap.original).group =>
      Y.oldTrace j f.val) (b.pos.atKey_scale a.pos (D.ratio y a.rep) t.2.1)
    have hs := eq.trans (Y.oldTrace_scale j (D.ratio y a.rep) (b.pos.atKey a.pos t.2.1))
    exact product_rescaled (Z.oldTrace k (b.neg.atKey a.neg t.2.2).val) a.ratio_eq hs
  have eq := congrArg (fun f : B.S.ConnectedTest (B.P d.pos.key).group =>
    Y.virtualTrace U.J j 0 f.val) (d.pos.atKey_scale rfl z p.1)
  have hs := eq.trans (Y.virtualTrace_scale (hv _ _ _) j z (d.pos.atKey rfl p.1))
  exact product_iff (Z.virtualTrace U.J k 0 (d.neg.atKey rfl p.2).val) hz hs he

end AubertFamily
end Langlands.Endoscopy.Classification.PacketTable
