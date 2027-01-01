import Langlands.Endoscopy.CoTempered.MixedAllCommon

/-! # Deriving ordered transfer and character comparisons at the mixed keys -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedAllCommon
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis PacketTable PacketTable.Transfers
open MixedComparisonKeys
open scoped Classical
universe u g r i o w t v k a l
set_option autoImplicit false

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : B.Transfers.{t,v,k,i,g,r,o,a}}
    {x y : Key K} {s : A (B.P x).I} {z : A (B.P y).I} {J : B.Duality} {M : B.Models}

section
open PacketTable.Transfers.OrderedCuts
variable (Y : D.OrderedCuts x s)

private theorem signed_expansion (hs : Y.rows.Weighted) (hJ : Y.Jacquet)
    (hI : Y.Induction) (hP : Y.PreservesSupport)
    (v vp vn) (h : D.SpectralPair x s v vp vn)
    (f) (hf : B.S.Support (B.P x) s f) (t) (ht : (D.E x s).Matches f t) :
    Y.ambient.expansion v f = Y.pos.expansion vp (left t) * Y.neg.expansion vn (right t) := by
  -- All Weyl classes selecting the same pair of cuts contribute the same value.
  let b : Y.Q × Y.R → ℂ := fun j => Y.jacquetPair j vp vn (Y.constants j t)
  calc
    _ = ∑ p, (-1 : ℂ) ^ Y.rows.ambient p * ∑ z, b (Y.rows.target p z) := by
      apply Finset.sum_congr rfl
      intro p _
      obtain ⟨U, hU, hsum⟩ := hJ v vp vn h p
      rw [Y.ambientRank, hsum _ (hP p f hf)]
      congr 1
      exact Finset.sum_congr rfl fun z _ => hI p z _ _ (hU z) f hf t ht
    _ = ∑ j, (-1 : ℂ) ^ Y.rows.endoscopic j * b j := hs b
    _ = _ := by
      unfold LocalGroup.Cuts.expansion
      rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
      simp only [Y.endoscopicRank, pow_add, b, jacquetPair, constants,
        Distribution.tensor_apply_tensor]
      exact mul_mul_mul_comm _ _ _ _

private theorem support_zero (x : Key K) (t : B.S.ConnectedTest (B.P x).group) :
    B.S.Support (B.P x) 0 t.val :=
  fun _ => ⟨fun _ => t.property, fun h => (h (B.P x).family.plus.zero_mem).elim⟩

/-- The calculation at one ordered transfer uses no range or temperedness
hypothesis on the ambient key. -/
theorem endoscopic_of_ordered (lem : Lemmas.{g,r,i,o,t,v,k,a})
    (e : J = B.duality M) (hy : Y.Inputs M) : D.EndoscopicAubert x J s := by
  intro v vp vn hpair f hf t ht
  obtain ⟨ha, hp, hn, hs, hr, hc, hd, hm, hl⟩ := hy
  have exp := lem.expansion lem.character M J e
  rw [exp x s _ ha v f hf,
    exp _ 0 _ hp vp _ (support_zero _ ((D.choice x s).pos.atKey rfl t.1)),
    exp _ 0 _ hn vn _ (support_zero _ ((D.choice x s).neg.atKey rfl t.2))]
  exact signed_expansion Y ((lem.sign Y.rows).2.mp hs) (lem.jacquet Y hr hm hl)
    (lem.induction Y hr hc hd) hc v vp vn hpair f hf t ht

end

private theorem support_move (h : (B.P x).group = (B.P y).group)
    (he : (B.P x).family.det s = (B.P y).family.det z)
    (f : B.S.Test (B.P x).group) (hf : B.S.Support (B.P x) s f) :
    B.S.Support (B.P y) z (h ▸ f) := by
  have hmem : s ∈ (B.P x).family.plus ↔ z ∈ (B.P y).family.plus := by
    change (B.P x).family.det s = 0 ↔ (B.P y).family.det z = 0
    rw [he]
  unfold ECR.Spectrum.Support at hf ⊢
  rw [hmem] at hf
  generalize (B.P y).group = H at h ⊢
  subst H
  exact hf

/-- The two keys need only have the same group index. Keep the equality of
connected tests and the equality of their values after applying `atKey`. -/
private theorem lift_test {N N' : Multiset B.C.Block} (p : B.Side x N) (q : B.Side y N')
    (h : q.key.G = p.key.G) (t : B.S.ConnectedTest p.factor.param.group) :
    ∃ t' : B.S.ConnectedTest q.factor.param.group, HEq t' t ∧
      HEq (p.atKey rfl t).val (q.atKey rfl t').val := by
  have hk : (B.P p.key).group = (B.P q.key).group :=
    B.unique ((B.group_eq _).trans (h.symm.trans (B.group_eq _).symm))
  have e : p.factor.param.group = q.factor.param.group :=
    (congrArg ECR.Parameter.group p.eq.symm).trans (hk.trans (congrArg ECR.Parameter.group q.eq))
  let t' := cast (congrArg B.S.ConnectedTest e) t
  have he : HEq t' t := cast_heq _ _
  exact ⟨t', he, B.S.connected_val_heq hk
    ((atKey_heq p rfl t).trans (he.symm.trans (atKey_heq q rfl t').symm))⟩

private theorem transfer (h : (B.P x).group = (B.P y).group)
    (he : (B.P x).family.det s = (B.P y).family.det z)
    (hp : (D.choice y z).pos.key.G = (D.choice x s).pos.key.G)
    (hn : (D.choice y z).neg.key.G = (D.choice x s).neg.key.G)
    (Y : D.OrderedCuts x s) (Z : D.OrderedCuts y z) (hy : Y.Realizes) (hz : Z.Realizes)
    (hc : Y.groupOrbits.Covers Z.groupOrbits)
    (f : B.S.Test (B.P x).group) (t : (D.E x s).Tests) (hf : B.S.Support (B.P x) s f)
    (ht : (D.E x s).Matches f t) : B.S.Support (B.P y) z (h ▸ f) ∧
      ∃ t' : (D.E y z).Tests, (D.E y z).Matches (h ▸ f) t' ∧ HEq t'.1 t.1 ∧ HEq t'.2 t.2 := by
  have hs := support_move h he f hf
  obtain ⟨p, ep, hp'⟩ := lift_test (D.choice x s).pos (D.choice y z).pos hp t.1
  obtain ⟨q, eq, hn'⟩ := lift_test (D.choice x s).neg (D.choice y z).neg hn t.2
  refine ⟨hs, ⟨p, q⟩, (hz _ hs _).mpr ?_, ep, eq⟩
  exact hc.matches (eqRec_heq _ _).symm hp' hn' ((hy _ hf _).mp ht)

private theorem virtual_test (e : J = B.duality M) (hc : ∀ H π, (M H).Computes π)
    (x : Key K) (s : A (B.P x).I) (π) (f) (hf : B.S.Support (B.P x) s f) :
    J.virtual (B.P x) s π f = J.sign _ π * B.S.theta _ (J.dual _ π) f := by
  subst J
  let H := (B.P x).group
  change (if B.C.kind H = .evenO ∧ s ∉ (B.P x).family.plus then
      (M H).outer π f else (M H).inner π f) =
    (-1 : ℂ) ^ (M H).rank π * (B.Y.group H).theta ((M H).dual π) f
  rw [(M H).theta_dual]
  split
  · next h => exact (hc H π f).2 ((hf h.1).2 h.2)
  · next h =>
      apply (hc H π f).1
      by_cases hk : B.C.kind H = .evenO
      · exact (hf hk).1 (by_contra fun hs => h ⟨hk, hs⟩)
      · exact fun y hy => (hy (B.Y.connected _ hk y)).elim

private theorem square (e : J = B.duality M) (H) (π) : J.sign H π ^ 2 = 1 := by
  subst J
  change ((-1 : ℂ) ^ (M H).rank π) ^ 2 = 1
  rw [pow_right_comm, neg_sq, one_pow, one_pow]

/-- At each source label use its ordered cuts for the Aubert comparison
and the cuts at its image for decomposition and transport. -/
theorem allCommon : AllCommonStatement.{u,g,r,i,o,w,t,v,k,a,l} := by
  intro lem V _ _ K L G Λ S W _ ok c C dual hρ hg I P T J M A R geo
  refine {
    onto := R.onto
    square := square R.agreement _
    posSquare := fun _ => square R.agreement _
    negSquare := fun _ => square R.agreement _
    hG := T.hG
    det := T.det
    evenO := fun h => ⟨(L.table K).splitComponentTests P.x, R.twists h⟩
    decompose := ?_
    transport := ?_
    endoscopic := ?_
    ecr2 := A.facts.source.ecr2
    virtual := virtual_test R.agreement R.computes _
    pos := fun _ π f => virtual_test R.agreement R.computes _ 0 π f.val (support_zero _ f)
    neg := fun _ π f => virtual_test R.agreement R.computes _ 0 π f.val (support_zero _ f) }
  · intro s f hf
    obtain ⟨Y, _, hy, hi, ht, _, _⟩ := geo s
    obtain ⟨k, hk, hm⟩ := ht f hf
    obtain ⟨m, g, t, hgt, rfl, _⟩ := (lem.lifting Y).2.1.mp hi f hf k hk hm
    refine ⟨m, g, t, ?_, fun j => ⟨(hgt j).1, (hy _ (hgt j).1 _).mpr (hgt j).2⟩⟩
    intro π
    exact map_sum (((L.table K).group P.x).theta π) g Finset.univ
  · intro s
    obtain ⟨Y, Z, hy, _, _, hc, inputs⟩ := geo s
    obtain ⟨_, _, _, _, hz, _⟩ := inputs
    exact transfer T.hG (T.det s) (A.pos s).group (A.neg s).group Y Z hy hz hc
  · intro s
    obtain ⟨_, Z, _, _, _, _, hz⟩ := geo s
    exact endoscopic_of_ordered Z lem R.agreement hz

end Langlands.Endoscopy.CoTempered.MixedAllCommon
