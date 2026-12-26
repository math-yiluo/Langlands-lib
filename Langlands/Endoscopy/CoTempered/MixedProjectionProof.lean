import Langlands.Endoscopy.CoTempered.MixedProjection

/-! # Projection of the four segment operators -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR MixedEndpoint MixedTableScope
open scoped Classical
universe t v k i g r o w f
namespace MixedProjection
variable {U : Type*} {p : U → Prop} {F A L R D : Module.End ℕ (U →₀ ℕ)}

private theorem fixed {z : U →₀ ℕ} (hz : Pure p z) : project p z = z :=
  (Finsupp.filter_eq_self_iff _ _).mpr hz

private theorem retained {x : U} (hx : p x) : project p (atom x) = atom x :=
  Finsupp.filter_single_of_pos p hx

private theorem deleted {x : U} (hx : ¬ p x) : project p (atom x) = 0 :=
  Finsupp.filter_single_of_neg p hx

private theorem inside (I : Module.End ℕ (U →₀ ℕ)) {x : U} (hx : p x) :
    cut p I (atom x) = I (atom x) := congrArg I (retained hx)

private theorem comm (h : ∀ x y, F (atom x) y ≠ 0 → (p x ↔ p y)) (z : U →₀ ℕ) :
    F (project p z) = project p (F z) := by
  rw [← Finsupp.sum_single z,Finsupp.sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul]
  apply congrArg (fun w : U →₀ ℕ => z x • w)
  change F (project p (atom x)) = project p (F (atom x))
  by_cases hx : p x
  · rw [retained hx]
    exact (fixed (fun y hy => (h x y hy).mp hx)).symm
  · rw [deleted hx,map_zero]
    exact ((Finsupp.filter_eq_zero_iff _ _).mpr fun y hy =>
      Classical.byContradiction fun ne => hx ((h x y ne).mpr hy)).symm

private theorem pair (h : ∀ z, F (project p z) = project p (F z))
    (J : PairDerivative F A L R D) : PairDerivative F (cut p A) (cut p L) (cut p R) (cut p D) := by
  constructor <;> intro z <;> simp only [cut,LinearMap.comp_apply, J.full,J.left,J.right,J.inner,h]

private theorem row (h : ∀ z, F (project p z) = project p (F z))
    {temp : U → Prop} {σ q v : U} (hs : p σ) (ha : Pure p (A (atom σ)))
    (J : Row F A L R D temp σ q v) :
    Nonempty (Row F (cut p A) (cut p L) (cut p R) (cut p D) temp σ q v) := by
  have hv := ha v J.inRow
  have hq : project p (atom q) = atom q := by
    rw [← J.previous,← h,retained hv]
  have hl : Pure p (L (atom σ)) := by
    have hp : Pure p (F (A (atom σ))) := (Finsupp.filter_eq_self_iff _ _).mp
      ((h _).symm.trans (congrArg F (fixed ha)))
    intro y hy
    apply hp
    rw [J.pair.full,Finsupp.add_apply,Finsupp.add_apply]
    omega
  refine ⟨{
    pair := pair h J.pair
    reduced := J.reduced
    inRow := by rw [inside A hs]; exact J.inRow
    previous := J.previous
    commute := ?_
    residual := ?_
    inner := ?_
    head := J.head
    positive := J.positive
    others := by rw [inside L hv]; exact J.others
    unique := ?_ }⟩
  · rw [inside A hs,inside L hs]
    change L (project p (A (atom σ))) = A (project p (L (atom σ)))
    rw [fixed ha,fixed hl,J.commute]
  · obtain ⟨z,hz,pure⟩ := J.residual
    have eq := fixed hl
    rw [hz,map_add,hq] at eq
    refine ⟨z,(inside L hs).trans hz,?_⟩
    change Pure temp (A (project p z))
    rw [add_left_cancel eq]
    exact pure
  · change Pure _ (D (project p (atom q)))
    rw [hq]
    exact J.inner
  · intro w hw he
    rw [inside A hs] at hw
    rw [inside L (ha w hw)] at he
    exact J.unique w hw he

private theorem laws (h : ∀ x y, F (atom x) y ≠ 0 → (p x ↔ p y)) : Laws p F where
  inside I _ hx := inside I hx
  support I x y hxy := by
    by_contra hx
    apply hxy
    change I (project p (atom x)) y = 0
    rw [deleted hx,map_zero,Finsupp.zero_apply]
  commutes I hi z := by
    change F (I (project p z)) = I (project p (F z))
    rw [hi,comm h]
  pair _ _ _ _ := pair (comm h)
  endpoint _ _ _ _ _ _ _ _ := row (comm h)

private theorem changeGroup {Q : Type t} {G H J : Index Q} (h : Within H J) :
    Within G H ↔ Within G J := by
  have fam : G.SameFamily H ↔ G.SameFamily J := by
    have hh := h.1
    cases G <;> cases H <;> cases J <;> simp_all [Index.SameFamily]
  unfold Within
  rw [fam,h.2]

end MixedProjection
open MixedProjection

theorem mixedProjection : MixedProjectionStatement.{t,v,k,i,g,r,o,w,f} := by
  intro V grp top K B W dec T E fld topE D G actual step
  constructor
  · intro τ
    change Within G (B.index (B.P τ.key).group) ↔ _
    rw [B.group_eq]
  · intro b d
    apply laws
    intro x y hxy
    have route : D.levi x.1 (D.rank b) y.1 ≠ none := by
      intro hn
      have eq := actual b d x y
      rw [TableJacquetData.Count,hn] at eq
      exact hxy eq
    exact changeGroup (step _ _ _ route)

end Langlands.Endoscopy.CoTempered
