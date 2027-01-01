import Langlands.Endoscopy.CoTempered.Initial.Readout
import Langlands.Endoscopy.CoTempered.Initial.SameTable
import Langlands.Endoscopy.CoTempered.InitialRecoveryProof

/-! # Recovery and residual signs for supported induction columns -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.InitialOnSupport
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet ECR
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Matrix
open scoped Classical

universe u g r i o w t v k a l h f
variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
  {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
  (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
  (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)
  (O : InitialOperators T)

universe e b
private theorem oddIntermediate {S : DerivativeSystem.{w,e} W} (M : Setting.{w,e,b} S)
    (hn : ¬Even M.n) (ho : ∀ c d, (c,1) ∈ M.φ₀ → (c,d) ∈ M.φ₀ → Odd d) :
    ∀ c d, (c,1) ∈ M.φ₀ + Multiset.replicate 2 (M.b,1) →
      (c,d) ∈ M.φ₀ + Multiset.replicate 2 (M.b,1) → Odd d := by
  intro c d h1 hd
  simp only [Multiset.mem_add, Multiset.mem_replicate, Prod.mk.injEq] at h1 hd
  rcases hd with h | ⟨_,_,rfl⟩
  · rcases h1 with h1 | ⟨_,rfl,_⟩
    · exact ho c d h1 h
    exact Nat.not_even_iff_odd.mp (fun he => hn ((M.parity d h).mp he))
  exact odd_one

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


/-- Incidence at zero and splitting with a witness in the table. -/
structure Lines : Prop where
  zero : ∀ b, b ∈ initialOnes c.X.φ₀ ∨ b = c.X.block ∧
      B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧ (b,1) ∉ c.X.φ₀ →
    O.AtZero b
  gaps : ∀ b, b ∈ initialGaps c.X.φ₀ ∨ b = c.X.block ∧
      B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧
      (∀ d, (b,d) ∉ c.X.φ₀) →
    AubertDerivative O.A (O.ind b) (O.ind b) ∧
    InitialRankOneOnSupport T.system T.spectrum.code O.A b (T.jac b 1) (O.ind b)

theorem dual (b : W) (d : ℕ) (hd : 2 ≤ d) : AubertDerivative O.A (T.jac b d) (O.neg b d) :=
  AubertDerivative.of_multiplicity (O.multiplicity b d hd)

variable (H : Lines c T O)

include H in
private theorem rules (φ : Multiset (W × ℕ)) (h : φ = c.X.φ₀ ∨
    φ = c.X.φ₀ + Multiset.replicate 2 (c.X.block,1) ∧
      B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b) :
    InitialRecoveryRulesOnSupport T.system T.spectrum.code O.A T.jac O.neg O.ind φ := by
  have hz (b) (hb : b ∈ initialOnes φ) : O.AtZero b := by
    apply H.zero
    rcases h with rfl | ⟨rfl,hg,hn⟩
    · exact .inl hb
    by_cases hm : (b,1) ∈ c.X.φ₀
    · exact .inl (mem_initialOnes.mpr hm)
    have he := (Multiset.mem_add.mp (mem_initialOnes.mp hb)).resolve_left hm
    exact .inr ⟨(Prod.mk.inj (Multiset.mem_replicate.mp he).2).1,hg,hn,hm⟩
  have hi (b) (hb : b ∈ initialGaps φ) : AubertDerivative O.A (O.ind b) (O.ind b) ∧
      InitialRankOneOnSupport T.system T.spectrum.code O.A b (T.jac b 1) (O.ind b) := by
    apply H.gaps
    rcases h with rfl | ⟨rfl,hg,hn⟩
    · exact .inl hb
    by_cases hm : (b,1) ∈ c.X.φ₀
    · exact .inl (gap_before_pair hb hm)
    have h1 := (mem_initialEven.mp (Finset.mem_sdiff.mp hb).1).1
    have he := (Multiset.mem_add.mp h1).resolve_left hm
    have he' := (Prod.mk.inj (Multiset.mem_replicate.mp he).2).1
    subst b
    exact .inr ⟨rfl,hg,hn,gap_empty hb hm fun _ hx => c.blocks.length_pos hx⟩
  refine ⟨T.initialCriterion,(checkFullCoefficients T.system T.spectrum.code T.jac T.initialTop).1,
    fun b hb => (hz b hb).highest,?_,fun b hb => (hz b hb).restrict,
    fun b hb => (hi b hb).1,fun b hb => (hi b hb).2⟩
  intro b hb d hd
  by_cases h1 : d = 1
  · subst d
    exact AubertDerivative.of_multiplicity (hz b hb).dual
  exact dual T O b d (by omega)

include H in
theorem recover (hr : InitialReduced T.system D.occ) :
    O.seg (O.A D.occ.code) = initialStandard c.X.φ₀ ∧
    T.system.param (O.res (O.A D.occ.code)) = initialRest c.X.φ₀ (initialPositive c.X.φ₀) := by
  have hp : T.system.param D.occ = c.X.φ₀ := D.param
  obtain ⟨hs,hp',_⟩ := initialRecoveryOnSupport _ _ _ T.jac _ _ _ _ O.standard D.occ
    (rules c T O H _ (.inl hp)) hr (by
      rw [hp]
      exact fun b d h1 hd => Nat.odd_iff.mpr (c.lengthParity b d 1 hd h1))
  rw [hp] at hs hp'
  exact ⟨hs,hp'⟩

private theorem tableThree (hp : T.Previous) (σ : T.system.Rep) (b : W) (d : ℕ)
    (hd : 3 ≤ d) (hk : (T.system.param σ).count (b,d) = 3)
    (hz : T.system.deriv b d σ = none) : Nonempty (T.spectrum.OddPrevious σ b d) := by
  have hm : (b,d) ∈ T.system.param σ := Multiset.count_pos.mp (by omega)
  have H := (T.top σ b d (by omega) hm).some
  exact hp σ b d (by omega) (show Odd ((T.system.param σ).count (b,d)) by
    rw [hk]; exact ⟨1,rfl⟩) (H.none_iff.mp hz)


private theorem pairRules (prev : T.Previous) : InitialPairRules T.system T.spectrum.code T.jac := by
  obtain ⟨_,h2,h3⟩ := checkFullCoefficients T.system T.spectrum.code T.jac T.initialTop
  refine ⟨h2,?_⟩
  intro σ φ b d hd hp hc hz
  have hk : (T.system.param σ).count (b,d) = 3 := by
    rw [hp, Multiset.count_add, hc, Multiset.count_replicate_self]
  obtain ⟨H⟩ := tableThree T prev σ b d hd hk hz
  have he := H.D.odd (show Odd ((T.system.param σ).count (b,d)) by rw [hk]; exact ⟨1,rfl⟩)
    (h3 σ b d hd hk hz)
  rw [H.lower] at he
  have ht : T.system.param H.τ = φ + Multiset.replicate 2 (b,d-2) := by
    have ht : T.system.param H.τ =
      JacquetBlocks.residualB (T.system.param σ) b d ((T.system.param σ).count (b,d)) := H.param
    rw [ht,hk,hp,JacquetBlocks.residualB,JacquetBlocks.added,ite_eq_left (show 2 < d from hd)]
    exact congrArg (· + Multiset.replicate 2 (b,d-2)) (add_tsub_cancel_right φ _)
  refine ⟨H.τ,?_,ht,fun c e hm => H.gen c e ?_⟩
  · change (T.jac b d ^ ((T.system.param σ).count (b,d)-1)) (Finsupp.single (T.spectrum.code σ) 1) =
      ((T.system.param σ).count (b,d)-1).factorial • Finsupp.single (T.spectrum.code H.τ) 1 at he
    rw [hk, show 3 - 1 = (2 : ℕ) from rfl, show Nat.factorial 2 = 2 from rfl] at he
    refine he.trans ?_
    have twice {U : Type (max g (r+1) v)} (q : U) :
        (2 : ℕ) • Finsupp.single q (1 : ℕ) = Finsupp.single q (2 : ℕ) := by
      rw [two_nsmul, ← Finsupp.single_add]
    exact twice (T.spectrum.code H.τ)
  · change (c,e) ∈ T.system.param H.τ
    rw [ht]
    exact Multiset.mem_add.mpr (.inl hm)


include H in
private theorem intermediate (E : InitialAmbientRow c T D)
    (hg : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)) (hn : ¬Even c.X.D.b)
    (σ : T.system.Rep) (hp : T.system.param σ = c.X.φ₀ + Multiset.replicate 2 (c.X.block,1))
    (hr : InitialReduced T.system σ) (hm : (c.X.block,1) ∈ T.system.param σ) :
    T.system.gen (O.res (O.A (T.spectrum.code σ))) c.X.block 1 =
      if Even ((T.system.param σ).count (c.X.block,1)) then -T.system.gen σ c.X.block 1
      else T.system.gen σ c.X.block 1 := by
  obtain ⟨_,hpar,hgen⟩ := initialRecoveryOnSupport _ _ _ T.jac _ _ _ _ O.standard σ
    (rules c T O H _ (.inr ⟨hp,hg,hn⟩)) hr (by
      rw [hp]
      exact oddIntermediate (E.setting hg) hn
        (fun b d h1 hd => Nat.odd_iff.mpr (c.lengthParity b d 1 hd h1)))
  exact (hgen c.X.block 1 (by rw [hpar,mem_initialRest_one]; exact hm)).trans
    (by simp only [mem_initialEven,hm,true_and])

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


open InitialOrdinary

private theorem residual (E : InitialAmbientRow c T D)
    (hg : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)) (hn : ¬Even c.X.D.b)
    (cat : BlockTraceCatalog B) (Z : InitialTemperedLabels T c c.T.τ c.T.fieldτ)
    (he : O.A E.occ.code = initialAmbientCode c)
    (hres : TableOcc.code (O.res (initialAmbientCode c)) =
      ⟨(B.P c.T.τ).group,(B.packet c.T.τ).label c.T.residualOcc⟩)
    (hgood : (B.P c.T.τ).bad = 0) :
    c.X.D.residualValue = T.system.gen (O.res (O.A E.occ.code)) c.X.block 1 := by
  let z : TableOcc B := ⟨c.T.τ,c.T.temp,hgood,c.T.residualOcc⟩
  have hr : O.res (initialAmbientCode c) = z := T.code hres
  obtain ⟨j,hj,_⟩ := c.T.oddGood (Nat.not_even_iff_odd.mp hn) hg
  rw [he,hr]
  exact (memberValue (B := B) (x := c.T.τ) (z := c.T.residualOcc) (j := j) c.T.residual hj).trans
    (tableGen T (z := z) (TemperedBlockLabels.faithful Z cat) j
      (residualLabel c T hg j hn hj Z)).symm

include H in
set_option maxHeartbeats 1100000 in
theorem sign (prev : T.Previous) (hr : InitialReduced T.system D.occ)
    (hg : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)) (E : InitialAmbientRow c T D)
    (he : O.A E.occ.code = initialAmbientCode c) (M : InitialSegmentLabels c)
    (hq : O.A D.occ.code = initialInducingCode c) (hi : O.ReadsAt S M.f (initialInducingCode c))
    (ha : O.ReadsAt S M.f (initialAmbientCode c))
    (hp : Even c.X.D.b → ¬(∃ d, (c.X.block,d) ∈ c.X.φ₀ ∧ c.X.D.b ≤ d) →
      0 < (c.X.D.b - lowerNeighbor c.X.φ₀ c.X.block c.X.D.b)/2 →
      O.PullAt S M.f (initialAmbientCode c))
    {emb : TableIrr B → List (W × ℤ × ℕ) → T.system.Rep → Prop}
    (opp : InitialOpposite O.neg O.res O.seg emb)
    (cat : BlockTraceCatalog B) (Z : InitialTemperedLabels T c c.T.τ c.T.fieldτ)
    (hgood : (B.P c.T.τ).bad = 0) :
    initialSign c.X.φ₀ c.X.block c.X.D.b =
      if Even c.X.D.b then c.X.D.ambientValue else c.X.D.ambientValue / c.X.D.residualValue := by
  let A := E.setting hg
  have hS := T.initialCriterion
  have hb : A.initialBlocks := by
    unfold InitialReduced at hr
    rw [show T.system.param D.occ = c.X.φ₀ from D.param] at hr
    exact hr
  have hf := InitialSegmentLabels.weil c M
  have hs := (recover c T D O H hr).1
  rw [hq] at hs
  have hm := (readInducing c T O hi).1.symm.trans hs
  obtain ⟨hs',hres⟩ := readAmbient c T O ha
  have hseg (hn : ¬Even A.n) :
      O.seg (O.A (T.spectrum.code (A.dual ()))) =
        initialStandard A.φ₀ + initialExtra A.b (A.n/2) := by
    change O.seg (O.A E.occ.code) = _
    rw [he,hs',recordHnt M.f c.mark.ρ _ _ c.X.gl hn,hm,hf]
    rfl
  have hmove (hn : ¬Even A.n) := initialMove opp A.φ₀ A.b (A.n/2) _ (hseg hn)
  have hval (hn : ¬Even A.n) := residual c T D O E hg hn cat Z he hres hgood
  have ht : A.IsHNT () := c.mark.hnt.isHighlyNonTempered
  rw [← E.ambient hg]
  change initialSign A.φ₀ A.b A.n =
    if Even A.n then A.p () A.b A.n else A.p () A.b A.n / c.X.D.residualValue
  by_cases hc : ¬Even A.n ∧ ∀ d, (A.b,d) ∉ A.φ₀
  · rw [ite_eq_right hc.1,hval hc.1]
    exact EmptyLine.comparison A hS hb () hc.1 hc.2
      (checkFullCoefficients T.system T.spectrum.code T.jac T.initialTop).2.1
      (fun d hd => dual T O A.b d (by omega)) O.res (hmove hc.1)
      (intermediate c T D O H E hg hc.1)
  have hI : (A.chosen ()).Inputs := by
    refine A.chosen_inputs () T.initialTop hS hb hc ?_
    intro hu hpos
    by_cases hn : Even A.n
    · obtain ⟨pull,hl,hl'⟩ := pullAmbient c T O (hp hn hu hpos)
      rw [← he] at hl'
      have hh := HalfEmbedding.of_hnt c.mark.hnt c.X.gl M.f hf hm hl hl'
      exact hh.prefix (dual T O A.b) _ (by change _ ≤ A.n / 2; omega)
    · obtain ⟨p,hpair,_,_⟩ := initialPeel _ _ _ _ opp _ _ _ _ (by
        intro x hx
        obtain ⟨b,hb,hx⟩ := Multiset.mem_sum.mp hx
        exact ⟨b,_,(Finset.mem_filter.mp hb).2,Multiset.mem_singleton.mp hx⟩) (hseg hn)
      exact prefix_of_pair hn (dual T O A.b) hpair _ (by omega)
  have h := (A.chosen ()).initialSign_eq hS hI hb () ⟨rfl,ht⟩
  change initialSign A.φ₀ A.b A.n =
    if Even A.n then A.p () A.b A.n else A.p () A.b A.n / A.initialResidual () at h
  rw [h]
  split
  · rfl
  next hn =>
    have hv : T.system.gen (O.res (O.A E.occ.code)) c.X.block 1 = A.initialResidual () :=
      checkResidual (A.chosen ()) hS hI hb () ⟨rfl,ht⟩ hn (pairRules T prev)
        (fun d hd => dual T O A.b d (by omega)) O.res (hmove hn)
        (intermediate c T D O H E hg hn)
    rw [hval hn,hv]

end Langlands.Endoscopy.CoTempered.InitialOnSupport
