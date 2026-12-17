import Langlands.Endoscopy.ECR.ParabolicDescent

/-! # Parabolic descent of the tempered distribution identity -/

noncomputable section
namespace Langlands.Endoscopy.ECR.Parabolic
open Packet Packet.BlockProjection
open Langlands.Endoscopy.Parameter Langlands.LocalFactor CommonClosure
open scoped Classical
universe u v w i g r o a t l

section Distribution
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
  {P Q : Parameter.{u,v,w,i} C} {B : Multiset C.Block} {e : P.I ↪ Q.I}
  {T : GeneralLinearData.{u,v,w,l} C B} {I : S.Irr P.group → S.Irr Q.group →₀ ℂ}
  {L : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P} {M : Spectrum.PacketAt.{u,v,w,i,g,r,o} S Q}
  {J : Induction T S P Q I}

private theorem split_total (P : Parameter C) (x : A P.I) :
    P.plus x + P.minus x = P.blocks := by
  have h : (Finset.univ.filter fun j => x j = 0).val +
      (Finset.univ.filter fun j => x j ≠ 0).val = Finset.univ.val :=
    Multiset.filter_add_not (fun j => x j = 0) _
  rw [Parameter.plus, Parameter.minus, add_right_comm, add_assoc P.bad, ← Multiset.map_add, h]
  rfl

namespace Cut
variable (c : Cut P Q e B)
include c

theorem blocks : Q.blocks = B + P.blocks + B.map C.dualConj := by
  have hmap : (Finset.univ.map e).val.map Q.block = Finset.univ.val.map P.block := by
    rw [Finset.map_val, Multiset.map_map, show Q.block ∘ e = P.block from (funext c.same).symm]
  simp only [Parameter.blocks, Catalog.expand, c.residual, Multiset.map_zero, zero_add, add_zero]
  rcases c.shape with ⟨h,rfl⟩ | ⟨j,k,hne,he,hd,h,rfl⟩
  · rw [h] at hmap
    rw [hmap]
  · rw [h] at hmap
    have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
    have h₁ : Finset.univ.val = j ::ₘ (Finset.univ.erase j).val :=
      (Multiset.cons_erase (Finset.mem_univ j)).symm
    have h₂ : (Finset.univ.erase j).val = k ::ₘ ((Finset.univ.erase j).erase k).val :=
      (Multiset.cons_erase hk).symm
    rw [h₁, h₂, Multiset.map_cons, Multiset.map_cons, hmap, ← he, Multiset.map_add,
      Multiset.map_singleton, hd, ← Multiset.singleton_add, ← Multiset.singleton_add]
    ac_rfl

theorem negative (x : A P.I) : Q.minus (pad e x) = P.minus x := by
  have hset : (Finset.univ.filter fun j => pad e x j ≠ 0) =
      (Finset.univ.filter fun j => x j ≠ 0).map e := by
    ext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hj
      have hk : pad e x (e k) = x k := congrFun (project_pad e x) k
      simp [hk]
    · have hz : pad e x j = 0 := by
        change (∑ k, x k • Packet.e (e k)) j = 0
        rw [Finset.sum_apply]
        exact Finset.sum_eq_zero fun k _ => by
          simp [Packet.e, show j ≠ e k from fun h => hj ⟨k,h.symm⟩]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hz, ne_eq, not_true, false_iff,
        Finset.mem_map]
      exact fun ⟨k,_,h⟩ => hj ⟨k,h⟩
  rw [Parameter.minus, hset, Finset.map_val, Multiset.map_map,
    show Q.block ∘ e = P.block from (funext c.same).symm]
  rfl

theorem sides (x : A P.I) : Sides P Q e B x := by
  have zero (R : Parameter C) (h : ∀ j, C.arthurDim (R.block j) = 1) : R.sArthur = 0 := by
    funext j
    simp [R.sArthur_eq, arthurElement, h]
  dsimp only [Sides]
  rw [zero P c.temperedP, zero Q c.temperedQ, add_zero, add_zero]
  refine ⟨c.negative x, add_right_cancel (b := P.minus x) ?_⟩
  rw [← c.negative x, split_total, c.blocks, c.negative x, add_right_comm (B + _),
    add_assoc B (P.plus x) (P.minus x), split_total]

theorem det (x : A P.I) : Q.family.det (pad e x) = P.family.det x :=
  BlockInclusion.det_pad (fun j => congrArg C.dim (c.same j).symm) x

end Cut

private theorem index_eq {G H : Kind} (h : H = .evenO → G = .evenO) :
    sheets G H * H.index = G.index := by
  cases G <;> cases H <;> simp_all [sheets, Kind.index]

private theorem sheets_ne (G H : Kind) : (sheets G H : ℂ) ≠ 0 := by
  unfold sheets
  split <;> norm_num

theorem Diagram.identities {x : A P.I} (d : Diagram J L M (x + P.sArthur) (pad e x + Q.sArthur))
    (h : Sides P Q e B x) : FactorIdentities d := by
  refine ⟨?_, ?_, index_eq J.index, index_eq d.factors.posIndex, congrArg Kind.index d.factors.negKind⟩
  · rw [d.large.split.neg.twisted, d.small.split.neg.twisted, d.factors.negEta, h.1]
  · rw [d.large.split.pos.twisted, d.small.split.pos.twisted, d.factors.posEta, h.2,
      Multiset.map_add, Multiset.map_add]

variable {z : A P.I} {y : A Q.I}
  {D : Endoscopic.{u,v,w,i,g,r,a,o,o} S P z} {H : Endoscopic.{u,v,w,i,g,r,a,o,o} S Q y}

theorem TensorRelation.apply {n : ℕ} (rel : TensorRelation L D n)
    {f : S.Test P.group} (hf : S.Support P z f) {h : Fin n → D.Tests}
    (hm : MatchesSum D f h) : ∑ j, D.value (h j) = S.distribution P L z f := by
  unfold TensorRelation at rel
  by_cases hn : n = 1
  · subst n
    rw [ite_eq_left rfl] at rel
    rw [MatchesSum, Fin.sum_univ_one] at hm
    rw [Fin.sum_univ_one]
    exact rel f hf (h 0) hm
  · rw [ite_eq_right hn] at rel
    exact rel f hf h hm

theorem TestLinearity.connected (lin : TestLinearity S P.group)
    (L : S.PacketAt P) (n : ℕ) (c : Fin n → ℂ) (h : Fin n → S.ConnectedTest P.group)
    (f : S.ConnectedTest P.group) (hf : ∀ x, f.val.val x = ∑ j, c j * (h j).val.val x) :
    S.connectedValue P L f = ∑ j, c j * S.connectedValue P L (h j) := by
  have he := lin n c (fun j => (h j).val) f.val hf
  simp only [Spectrum.connectedValue, Spectrum.distribution, he, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem Factors.value_eq (F : Factors T D H) {h : H.Tests} {k : D.Tests}
    (link : F.Linked h k) : H.value h = D.value k := by
  let d := sheets (C.kind H.split.pos.param.group) (C.kind D.split.pos.param.group)
  let U := F.ct h.1
  let χ := T.twisted H.split.pos.eta H.split.pos.isCharacter
  obtain ⟨hk, ⟨b,c,hb,hc,hpos⟩, ⟨b',c',hb',hc',hneg⟩⟩ := link
  unfold Endoscopic.value
  congr 1
  · have he := F.linear.connected D.posPacket U.n
        (fun j => (d : ℂ)⁻¹ * χ (U.gl j)) U.rest k.1 (by
          intro x
          simpa only [Expansion.average, Finset.mul_sum, mul_assoc, U, d, χ] using congrFun hk x)
    rw [he, ← F.pos.ecr b h.1 hb]
    rw [← inv_mul_cancel_left₀ (show (d : ℂ) ≠ 0 from sheets_ne _ _)
      (F.pos.datum.extendedTheta b), hpos, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [F.pos₀.ecr _ _ (hc j), mul_assoc]
  · rw [← F.neg.ecr _ _ hb', ← F.neg₀.ecr _ _ hc', hneg]

namespace Induction
variable (J : Induction T S P Q I) {f : S.Test Q.group} {f₀ : S.Test P.group}

theorem support (c : Cut P Q e B) {x : A P.I} (hf : S.Support Q (pad e x) f)
    (hc : f₀.val = J.contract f) : S.Support P x f₀ := by
  intro he
  have hf' := hf (J.index he)
  have hx : pad e x ∈ Q.family.plus ↔ x ∈ P.family.plus := by
    rw [GoodFamily.plus, GoodFamily.plus, LinearMap.mem_ker, LinearMap.mem_ker, c.det]
  have vanish (z : S.Point P.group)
      (hz : ∀ y, (S.inIdentity Q.group y ↔ S.inIdentity P.group z) → f.val y = 0) :
      f₀.val z = 0 := by
    rw [hc, contract, Expansion.average]
    apply mul_eq_zero_of_right
    exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (J.component f j z hz)
  constructor
  · intro h z hz
    exact vanish z fun y hy => hf'.1 (hx.mpr h) y (mt hy.mp hz)
  · intro h z hz
    exact vanish z fun y hy => hf'.2 (mt hx.mp h) y (hy.mpr hz)

theorem trace_contract (hc : f₀.val = J.contract f) (π : S.Irr P.group) :
    S.realize Q.group (I π) f =
      (sheets (C.kind Q.group) (C.kind P.group) : ℂ) * S.theta P.group π f₀ := by
  let d := sheets (C.kind Q.group) (C.kind P.group)
  have he := J.linear (J.ct f).n (fun j => (d : ℂ)⁻¹ * T.theta ((J.ct f).gl j))
    (J.ct f).rest f₀ (by
      intro z
      rw [hc]
      simp only [contract, Expansion.average, Finset.mul_sum, mul_assoc, d]) π
  rw [J.trace, he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc (d : ℂ)⁻¹, mul_inv_cancel_left₀
    (show (d : ℂ) ≠ 0 from sheets_ne _ _)]

theorem weighted_contract (L : S.PacketAt P) (hc : f₀.val = J.contract f) (x : A P.I) :
    S.weightedValue L I (P.family.centralRelations.mkQ x) f =
      ((C.kind Q.group).index : ℂ) * S.distribution P L (x + P.sArthur) f₀ := by
  rw [← index_eq J.index, Nat.cast_mul, mul_assoc, S.distribution_shift L x f₀,
    Spectrum.weightedValue, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [J.trace_contract hc, mul_left_comm]

end Induction

theorem Diagram.compare {x : A P.I} (d : Diagram J L M (x + P.sArthur) (pad e x + Q.sArthur))
    (c : Cut P Q e B) {f : S.Test Q.group} (hf : S.Support Q (pad e x) f) :
    S.weightedValue L I (P.family.centralRelations.mkQ x) f =
      ∑ j, M.pairing j (Q.family.centralRelations.mkQ (pad e x)) * S.theta Q.group (M.label j) f := by
  have hQ := (S.support_shift Q (pad e x) f).mpr hf
  obtain ⟨n,h,k,f₀,hh,hc,hk,link,large,small⟩ := d.transfer f hQ
  have hP := (S.support_shift P x f₀).mpr (J.support c hf hc)
  rw [J.weighted_contract L hc, ← S.distribution_shift M, ← large.apply hQ hh, ← small.apply hP hk]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => (d.factors.value_eq (link j)).symm)

theorem supported : SupportedStatement.{u,v,w,i,g,r,o,a,t,l} := by
  intro C S P Q B e T I J L M c dd
  refine ⟨c.sides, fun x d => d.identities (c.sides x), ?_⟩
  intro x f hf
  obtain ⟨d⟩ := dd x (c.sides x)
  exact d.compare c hf

end Distribution

section ExchangeBack
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
  {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E} {R : WeilCatalog C s}
  {S : Spectrum.{u,v,w,g,r} C} {P : Parameter.{u,v,w,i} C} {σ : Exchange R}

/-- Exchanging the two SL₂ factors keeps the full dimension of every block,
so both determinant components have the same support condition. -/
theorem Original.support (U : Original σ P) (y : A P.I) (f : S.Test P.group) :
    S.Support U.param y f ↔ S.Support P y f := by
  have hd : U.param.family.dim = P.family.dim :=
    funext fun j => congrArg Sigma.fst (σ.realize (P.block j))
  have hdet : U.param.family.det = P.family.det := congrArg dimParity hd
  unfold Spectrum.Support GoodFamily.plus
  rw [hdet]
  rfl

/-- Reindex the packet sum with any evaluation of the representation label. -/
theorem Transport.sum_eq {U : Original σ P} {L : S.PacketAt P} (N : Transport U L)
    (x : A P.I) (v : S.Irr P.group → ℂ) :
    ∑ j, N.packet.pairing j (U.param.family.centralRelations.mkQ x) * v (N.packet.label j) =
      ∑ j, L.pairing j (P.family.centralRelations.mkQ x) * v (L.label j) := by
  rw [← Equiv.sum_comp N.occ]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg₂ (· * ·) (N.pairing j x) (congrArg v (N.label j))

end ExchangeBack

/-- Return the unshifted comparison to the exchanged presentation, then
use the inclusion of component groups in the sign argument. -/
theorem leviOfSupported : SupportedStatement.{u,v,w,i,g,r,o,a,t,l} →
    LeviStatement.{u,v,w,i,g,r,o,a,t,l} := by
  intro h p hp F E C s R S X keep A L σ U V N M
  constructor
  · have hbad : U.param.bad = 0 := by simp [Original.param, A.good]
    have hsame : ∀ j, U.param.block j = V.param.block (A.f j) :=
      fun j => congrArg σ.swap (A.same j)
    rcases A.shape with hfull | ⟨j, k, hjk, heq, hkeep⟩
    · exact ⟨V.param.bad, hbad, hsame, Or.inl ⟨A.covers.trans hfull, rfl⟩,
        U.goodLength, V.goodLength, V.badLength⟩
    · exact ⟨V.param.bad + {V.param.block j}, hbad, hsame,
        Or.inr ⟨j, k, hjk, congrArg σ.swap heq, V.fixed j, A.covers.trans hkeep, rfl⟩,
        U.goodLength, V.goodLength, V.badLength⟩
  intro B hc T I J hd
  have htem := (h J N.packet M.packet hc hd).2.2
  have hsup : S.SupportedIdentity L X.old (pad A.f) I := by
    intro x f hf
    have ht := htem x f ((V.support (pad A.f x) f).mpr hf)
    unfold Spectrum.weightedValue at ht ⊢
    exact (N.sum_eq x (fun π => S.realize X.param.group (I π) f)).symm.trans
      (ht.trans (M.sum_eq (pad A.f x) (fun π => S.theta X.param.group π f)))
  refine ⟨hsup, ?_⟩
  intro sign hs hm hi ht
  let K := SignOccurrence.LeviPacket.ofSupported A L sign I hs hm hi ht hsup
  obtain ⟨j, hj, hu⟩ := K.unique
  exact ⟨j, ⟨hj, K.distinguished hj⟩, fun k hk => hu k hk.1⟩

/-- Supported parabolic descent and the distinguished inducing occurrence. -/
theorem parabolicDescent : ParabolicDescentStatement.{u,v,w,i,g,r,o,a,t,l} :=
  ⟨supported, leviOfSupported supported⟩

end Langlands.Endoscopy.ECR.Parabolic
