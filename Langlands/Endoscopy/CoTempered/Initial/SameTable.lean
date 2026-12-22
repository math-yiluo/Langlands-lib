import Langlands.Endoscopy.CoTempered.Initial.Parameters
import Langlands.Endoscopy.Parameter.BlockConjugacy

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet ECR
open Langlands.LocalFactor CommonClosure
open scoped Classical

universe u g r i o w t v k a l h f
variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
  {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
  (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
  (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)

private theorem memberValue {x : Key K} {z : (B.packet x).Occ} {p : StarMember.{g,r,i,o}}
    {s : Option p.J} {j : (B.P x).I} (hp : p = StarMember.ofKey B x z)
    (hs : HEq s (some j)) : p.value s = B.sign x z (e j) := by
  subst p
  cases eq_of_heq hs
  rfl

private theorem tableGen {z : TableOcc B} {b : W} {d : ℕ}
    (hs : ∀ j j', T.L.label z.key j = T.L.label z.key j' →
      (B.P z.key).block j = (B.P z.key).block j')
    (j : (B.P z.key).I) (hj : T.L.label z.key j = (b,d)) :
    T.system.gen z b d = B.sign z.key z.occ (e j) := by
  have H := TableOcc.gen_of_label T.L (z := z) (fun i k h =>
    congrArg (fun y => (B.packet z.key).pairing z.occ y)
      ((B.P z.key).family.gen_eq (hs i k h))) j
  rw [hj] at H
  exact H

local notation "Φ" => c.X.φ₀ + Multiset.replicate 2 (c.X.block,c.X.D.b)

namespace InitialAmbientRow
variable {c T D} (E : InitialAmbientRow c T D)
  (hg : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j))


abbrev len (j : (B.P c.key).I) := B.C.arthurDim ((B.P c.key).block j)

include hg in
theorem family : ofFamily E.base (len (c := c)) = Φ := by
  have h1 (j : Fin c.pres.t) : j = c.T.j := by
    have := c.T.one
    exact Fin.ext (by omega)
  let I := {j // B.C.goodType (B.P c.key).group (c.pres.gl j)}
  have hu : (Finset.univ : Finset I) = {⟨c.T.j,hg⟩} := by
    ext j
    exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr (Subtype.ext (h1 j.val)))
  have hcard : Fintype.card (I × Bool) = 2 := by
    have hi : Fintype.card I = 1 := by rw [← Finset.card_univ,hu,Finset.card_singleton]
    simp [Fintype.card_prod,hi]
  rw [ofFamily,← Multiset.map_univ_val_equiv c.pres.places, Multiset.map_map,map_univ_sum,
    c.blocks.blocks,ofFamily]
  congr 1
  · refine Multiset.map_congr rfl fun j _ => ?_
    change (E.base (c.pres.keep j),B.C.arthurDim ((B.P c.key).block (c.pres.places (.inl j)))) = _
    rw [E.keeps,c.pres.keeps]
  · have h (p : I × Bool) :
        (E.base (c.pres.places (.inr p)),len (c := c) (c.pres.places (.inr p))) =
          (c.X.block,c.X.D.b) := by
      obtain ⟨j,s⟩ := p
      rw [E.inserts,len,c.pres.inserts,h1 j.val,c.T.adim]
    have hm := Multiset.map_congr (s := (Finset.univ : Finset (I × Bool)).val)
      (t := (Finset.univ : Finset (I × Bool)).val) rfl (fun j _ => h j)
    refine hm.trans ?_
    simp [Multiset.map_const',hcard]

include hg in
theorem param : T.system.param E.occ = Φ := by
  change Finset.univ.val.map (T.L.label E.row.swap.original) = _
  rw [← Multiset.map_univ_val_equiv E.index, Multiset.map_map, ← E.family hg,ofFamily]
  exact Multiset.map_congr rfl fun j _ => E.label j

include hg in
private theorem parity (b : W) (d n : ℕ) (hd : (b,d) ∈ Φ) (hn : (b,n) ∈ Φ) :
    Even d ↔ Even n := by
  simp only [Multiset.mem_add,Multiset.mem_replicate,Prod.mk.injEq] at hd hn
  rcases hd with hd | ⟨_,rfl,rfl⟩
  · rcases hn with hn | ⟨_,rfl,rfl⟩
    · rw [Nat.even_iff,Nat.even_iff,c.lengthParity b d n hd hn]
    exact (c.blocks.parity d hd).mp hg
  rcases hn with hn | ⟨_,_,rfl⟩
  · exact ((c.blocks.parity n hn).mp hg).symm
  exact Iff.rfl

include hg in
theorem values (b : W) (d : ℕ) (j : (B.P c.key).I) (hj : E.base j = b)
    (hd : len (c := c) j = d) :
    B.sign c.key c.T.ambientOcc (e j) = correction Φ b d * T.system.gen E.occ b d := by
  subst b d
  have mem (k) : (E.base k,len (c := c) k) ∈ Φ := by
    rw [← E.family hg,ofFamily]
    exact Multiset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩
  have hp (k k') (he : D.basis (E.base k) = D.basis (E.base k')) :
      Even (len (c := c) k) ↔ Even (len (c := c) k') :=
    parity (c := c) hg _ _ _ (mem k) (by rw [D.basis.injective he]; exact mem k')
  let z := (B.P c.key).family.centralRelations.mkQ (e j)
  have hv := E.assigned.choose_spec.2 (E.assigned.choose.symm c.T.ambientOcc) z
  rw [Equiv.apply_symm_apply] at hv
  rw [tableGen T (z := E.occ) E.faithful (E.index j) (E.label j)]
  refine hv.trans (congrArg₂ (fun x y : ℂ => x * y) ?_
    (congrArg (fun x => (B.packet E.row.swap.original).pairing E.occ.occ x) (E.generator j)))
  refine (overlapCharacter_eq_correction E.row.weights _ E.row.iso D.I.invol
    (fun k => D.basis (E.base k)) E.fixed E.middle hp j).trans ?_
  rw [← E.family hg,correction_ofFamily,correction_ofFamily]
  simp only [D.basis.injective.eq_iff]

include hg in
theorem ambient : correction Φ c.X.block c.X.D.b * T.system.gen E.occ c.X.block c.X.D.b =
    c.X.D.ambientValue := by
  let q := c.pres.places (.inr (⟨c.T.j,hg⟩,false))
  have hs := c.T.su
  rw [starGenerator,dite_eq_left hg] at hs
  refine (E.values hg _ _ q (E.inserts _ _) ?_).symm.trans
    (memberValue (B := B) (x := c.key) (z := c.T.ambientOcc) (j := q) c.T.ambient hs).symm
  unfold q len
  rw [c.pres.inserts]
  exact c.T.adim

include hg in
theorem restrict (b : W) (d : ℕ) (hm : (b,d) ∈ c.X.φ₀) :
    T.system.gen E.occ b d = T.system.gen D.occ b d := by
  have h := hm
  rw [c.blocks.blocks,ofFamily] at h
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp h
  obtain ⟨hb,hd⟩ := Prod.mk.inj hj
  have ha := E.values hg b d (c.pres.keep j) ((E.keeps j).trans hb) (by
    change B.C.arthurDim ((B.P c.key).block (c.pres.places (.inl j))) = _
    rw [c.pres.keeps]
    exact hd)
  have hr := c.mark.realizes.2 c.y (e j)
  rw [BlockProjection.pad_e,← c.mark.ambient,← c.mark.inducing] at hr
  have hv := c.blocks.values j
  rw [hb,hd] at hv
  have he : correction Φ b d = correction c.X.φ₀ b d := by
    by_cases he : b = c.X.block
    · rw [he]
      simp only [correction,baseCount_add_pair,pow_add,neg_one_sq,mul_one]
    simp [correction,baseCount,he]
  rw [hr,← hv,D.values c.lengthParity b d hm,he] at ha
  exact mul_left_cancel₀ (by unfold correction; split <;> simp) ha.symm

def setting (hg : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)) :
    Setting.{w,max o t,0} T.system where
  φ₀ := c.X.φ₀
  b := c.X.block
  n := c.X.D.b
  n_pos := c.X.D.factors.b.pos
  len_pos := fun _ hm => c.blocks.length_pos hm
  parity := fun d hm => (c.blocks.parity d hm).mp hg
  σ₀ := D.occ
  param₀ := D.param
  p₀ := c.X.p₀
  pairing₀ := D.values c.lengthParity
  Summand := Unit
  dual := fun _ => E.occ
  param := fun _ => E.param hg
  p := fun _ b d => correction Φ b d * T.system.gen E.occ b d
  pairing := fun _ _ _ _ => rfl
  restrict := fun _ => E.restrict hg
  separate := fun _ _ _ => Subsingleton.elim _ _
  IsHNT := fun _ => S.IsHighlyNonTempered
    (c.X.D.ambient.packet.label c.X.D.ambient.occ) c.mark.ρ c.X.D.factors.a c.X.D.factors.b
    c.mark.hnt.m₀ c.mark.hnt.τ₀

end InitialAmbientRow

private theorem tableRead (σ : T.system.Rep) (b : W) (d : ℕ) (hd : 2 ≤ d)
    (hm : (b,d) ∈ T.system.param σ) : T.system.deriv b d σ =
    readJacquet T.spectrum.code ((T.jac b d ^ (T.system.param σ).count (b,d))
      (Finsupp.single (T.spectrum.code σ) 1)) := by
  obtain ⟨_,H⟩ := T.initialTop σ b d hd hm
  refine Eq.trans ?_ (congrArg (readJacquet T.spectrum.code) H.power.symm)
  cases T.system.deriv b d σ with
  | none => simp [readJacquet]; rfl
  | some τ => exact (readJacquet_single _ τ (Nat.factorial_ne_zero _)).symm

private theorem tableThree (hp : T.Previous) (σ : T.system.Rep) (b : W) (d : ℕ)
    (hd : 3 ≤ d) (hk : (T.system.param σ).count (b,d) = 3)
    (hz : T.system.deriv b d σ = none) : Nonempty (T.spectrum.OddPrevious σ b d) := by
  have hm : (b,d) ∈ T.system.param σ := Multiset.count_pos.mp (by omega)
  have H := (T.top σ b d (by omega) hm).some
  exact hp σ b d (by omega) (show Odd ((T.system.param σ).count (b,d)) by
    rw [hk]; exact ⟨1,rfl⟩) (H.none_iff.mp hz)

variable (H : InitialTableInputs.{u,g,r,i,o,w,t,v,k,a,l,h,f} c P T D)

include H in
private theorem tablePrevious (hp : T.Previous) (b : W) (d : ℕ) (hd : 2 ≤ d)
    (hm : (b,d) ∈ c.X.φ₀) (hk : 2 ≤ c.X.φ₀.count (b,d))
    (hz : T.system.deriv b d D.occ = none) :
    Nonempty (PreviousDerivative (T.jac b d) (T.spectrum.code D.occ) (c.X.φ₀.count (b,d))) := by
  by_cases he : Even (c.X.φ₀.count (b,d))
  · exact H.even b d hd hm hk he hz
  rw [← D.param] at he hm ⊢
  obtain ⟨U⟩ := hp D.occ b d hd (Nat.not_even_iff_odd.mp he)
    ((T.top D.occ b d hd hm).some.none_iff.mp hz)
  exact ⟨U.D⟩

private theorem auberteq {x : Key K} (Y : B.AubertRow D.I x)
    (ha : Y.Assigned D.dual) (z : (B.packet x).Occ)
    (hz : (B.P Y.swap.original).bad = 0)
    (hu : let σ : TableOcc B := ⟨Y.swap.original,Y.swap.tempered,hz,ha.choose.symm z⟩
          H.A σ.code = ⟨(B.P σ.key).group,D.dual.dual _ ((B.packet σ.key).label σ.occ)⟩) :
    H.A (TableOcc.code (B := B) ⟨Y.swap.original,Y.swap.tempered,hz,ha.choose.symm z⟩) =
      ⟨(B.P x).group,(B.packet x).label z⟩ := by
  rw [hu]
  have he : (B.P Y.swap.original).group = (B.P x).group :=
    B.unique ((B.group_eq Y.swap.original).trans (B.group_eq x).symm)
  have hv := ha.choose_spec.1 (ha.choose.symm z)
  rw [Equiv.apply_symm_apply] at hv
  have haux {p q : B.C.G} (h : p = q) (y : B.S.Irr p) :
      HEq (D.dual.dual p y) (D.dual.dual q (h ▸ y)) := by subst q; rfl
  refine Sigma.ext he ?_
  change (B.packet x).label z = D.dual.dual _ (Y.swap.old.label _) at hv
  rw [hv]
  exact haux he _

private theorem gap_before_pair {φ : Multiset (W × ℕ)} {b c : W}
    (hc : c ∈ initialGaps (φ + Multiset.replicate 2 (b,1)))
    (hm : (c,1) ∈ φ) : c ∈ initialGaps φ := by
  obtain ⟨he,hp⟩ := Finset.mem_sdiff.mp hc
  have hl : lengths (φ + Multiset.replicate 2 (b,1)) c = lengths φ c := by
    ext d
    rw [mem_lengths,mem_lengths,Multiset.mem_add,Multiset.mem_replicate]
    exact ⟨fun h => h.elim id (fun h => (Prod.mk.inj h.2).2.symm ▸ hm),Or.inl⟩
  refine Finset.mem_sdiff.mpr ⟨mem_initialEven.mpr ⟨hm,?_⟩,?_⟩
  · have hc' := (mem_initialEven.mp he).2
    rw [Multiset.count_add,Multiset.count_replicate] at hc'
    split at hc' <;> simp_all [Nat.even_iff]
  · exact fun h => hp (Finset.mem_filter.mpr ⟨he,by
      unfold initialY; rw [hl]; exact (Finset.mem_filter.mp h).2⟩)

private theorem gap_empty {φ : Multiset (W × ℕ)} {b : W}
    (hc : b ∈ initialGaps (φ + Multiset.replicate 2 (b,1)))
    (hm : (b,1) ∉ φ) (hp : ∀ x ∈ φ, 0 < x.2) : ∀ d, (b,d) ∉ φ := by
  intro d hd
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp hc
  have hh : d ≤ (lengths (φ + Multiset.replicate 2 (b,1)) b).sup id :=
    Finset.le_sup (f := id) (mem_lengths.mpr (Multiset.mem_add.mpr (.inl hd)))
  have hpos : 0 < d := hp _ hd
  have h1 : d ≠ 1 := fun h => hm (h ▸ hd)
  apply hn
  exact Finset.mem_filter.mpr ⟨he,by unfold initialY; omega⟩

local notation "q₀" => initialInducingCode c
local notation "qπ" => initialAmbientCode c

namespace InitialSameTable
variable {c P T D H} (Z : InitialSameTable c P T D H)
  (hg : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j))

include hg in
theorem residualValue (hn : ¬Even c.X.D.b) : c.X.D.residualValue =
    T.system.gen (H.res (H.A (T.spectrum.code Z.E.occ))) c.X.block 1 := by
  let z : TableOcc B := ⟨c.T.τ,c.T.temp,Z.good hn,c.T.residualOcc⟩
  have he : H.A (T.spectrum.code Z.E.occ) = qπ :=
    auberteq c P T D H Z.E.row Z.E.assigned _ Z.E.good (Z.aubert _ (.inr rfl))
  have hres : H.res qπ = z := T.code (Z.residual hn)
  obtain ⟨j,hj,_⟩ := c.T.oddGood (Nat.not_even_iff_odd.mp hn) hg
  rw [he,hres]
  exact (memberValue (B := B) (x := c.T.τ) (z := c.T.residualOcc) (j := j) c.T.residual hj).trans
    (tableGen T (z := z) (Z.faithful hn) j (Z.label j hn hj)).symm

def data (hg : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)) (hp : T.Previous) :
    SameTypeData.{u,g,r,i,o,w,max o t,max (r+1) g v,0,f,i,i,max g (r+1),max g (r+1),o,o}
      c.X P where
  S := T.system
  M := Z.E.setting hg
  φ := rfl
  weil := rfl
  len := rfl
  π := ()
  hnt := c.mark.hnt.isHighlyNonTempered
  ambient := Z.E.ambient hg
  U := TableIrr B
  j := T.spectrum.code
  A := H.A
  D := T.jac
  D' := H.D'
  base := T.initialBase
  read := tableRead T
  tables := by
    intro σ b d hd hm
    obtain ⟨M,hM⟩ := T.initialTop σ b d hd hm
    exact ⟨M,hM.source,hM.target⟩
  dual := H.dual
  previous := tablePrevious c P T D H hp
  jacquet := H.expansion
  three := tableThree T hp
  res := H.res
  residual := Z.residualValue hg
  I := H.I
  seg := H.seg
  emb := Z.emb
  opposite := Z.opposite
  standard := H.standard
  zero := by
    intro b hb
    change b ∈ initialOnes (if Even c.X.D.b then c.X.φ₀ else
      c.X.φ₀ + Multiset.replicate 2 (c.X.block,1)) at hb
    split at hb
    · exact H.zero b hb
    next hn =>
      by_cases hm : (b,1) ∈ c.X.φ₀
      · exact H.zero b (mem_initialOnes.mpr hm)
      have he := (Multiset.mem_add.mp (mem_initialOnes.mp hb)).resolve_left hm
      have he' := (Prod.mk.inj (Multiset.mem_replicate.mp he).2).1
      subst b
      exact Z.zero hn hm
  rankOne := by
    intro b hb
    change b ∈ initialGaps (if Even c.X.D.b then c.X.φ₀ else
      c.X.φ₀ + Multiset.replicate 2 (c.X.block,1)) at hb
    split at hb
    · exact H.rankOne b hb
    next hn =>
      by_cases hm : (b,1) ∈ c.X.φ₀
      · exact H.rankOne b (gap_before_pair hb hm)
      have h1 := (mem_initialEven.mp (Finset.mem_sdiff.mp hb).1).1
      have he := (Multiset.mem_add.mp h1).resolve_left hm
      have he' := (Prod.mk.inj (Multiset.mem_replicate.mp he).2).1
      subst b
      exact Z.rankOne hn (gap_empty hb hm fun _ hx => c.blocks.length_pos hx)

theorem matchesData (hp : T.Previous) : (Z.data hg hp).Matches c.mark.hnt := by
  have h₀ : H.A (T.spectrum.code D.occ) = q₀ :=
    auberteq c P T D H D.row D.assigned _ D.good (Z.aubert _ (.inl rfl))
  have hπ : H.A (T.spectrum.code Z.E.occ) = qπ :=
    auberteq c P T D H Z.E.row Z.E.assigned _ Z.E.good (Z.aubert _ (.inr rfl))
  refine ⟨Z.f,Z.weil,?_,?_,?_⟩
  · exact (congrArg H.seg h₀).trans Z.inducing
  · exact fun hn => (congrArg H.seg hπ).trans (Z.ambient hn)
  intro hn htop hlen
  obtain ⟨pull,hp',he⟩ := Z.half hn htop hlen
  rw [← hπ] at he
  exact ⟨pull,hp',he⟩

end InitialSameTable

theorem checkSameTable (hp : T.Previous)
    (h : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
      Nonempty (InitialSameTable c P T D H)) :
    B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
      ∃ z : SameTypeData.{u,g,r,i,o,w,max o t,max (r+1) g v,0,f,i,i,max g (r+1),max g (r+1),o,o}
        c.X P, z.Matches c.mark.hnt := by
  intro hg
  obtain ⟨Z⟩ := h hg
  exact ⟨Z.data hg hp,Z.matchesData hg hp⟩

local notation "F₀" => c.X.D.factors

theorem initialTableCheck (U : InitialBases c)
    (hA : ArthurBlocksStatement.{u}) (hM : InitialArthurMatrix c U) (hp : T.Previous)
    (hstd : InitialFamilyShape (F₀).F (F₀).E (F₀).φπ₀ U.ρ
      (standardTwists (T.system.param (H.res (H.A (T.spectrum.code D.occ))))
        (H.seg (H.A (T.spectrum.code D.occ)))))
    (hT : TensorBlocksStatement.{u}) (hB : BlockGammaStatement.{u,u})
    (hs : WeilSpectrumStatement.{u,u}) (hL : BlockLambdaStatement.{u})
    (h : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
      Nonempty (InitialSameTable c P T D H)) :
    c.X.Almost P → c.X.D.Equation :=
  parameterCheck c P T D H U hA hM hp hstd hT hB hs hL (checkSameTable c P T D H hp h)

end Langlands.Endoscopy.CoTempered
