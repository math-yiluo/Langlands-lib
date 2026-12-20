import Langlands.Endoscopy.Tempered.WeakGlobalization
import Langlands.Endoscopy.Tempered.WeakPlacesProof
import Langlands.Endoscopy.Tempered.WeakFamilyProof
import Langlands.Endoscopy.Tempered.WeakComponentsProof

/-! # Globalizing the standard image and its comparison data -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered.WeakGlobalization
open NumberField Parameter Parameter.GlobalGL Real.RestrictedTrace

universe i k u w t s m r n l j
variable {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]
  {D : LocalData I W} {P : Setting.{k,u}} {A : D.Simple P.C}

namespace Infinity
variable (R : Infinity P A)

private theorem angular (hm : D.series = .mok) (v : InfinitePlace P.K) (a : I) :
    ∃ p, .angular p ∈ R.simple v a ∧ ∀ b, .angular p ∈ R.simple v b → b = a := by
  obtain ⟨hcard,hu⟩ := R.unitary hm v a
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < (R.simple v a).card by rw [hcard]; exact (D.rank a).property)
  obtain ⟨p,rfl,h⟩ := hu x hx
  exact ⟨p,hx,h⟩

private theorem parts_eq (v : InfinitePlace P.K) {b : Generator P} {a : I}
    (h : A.entry a = b.val) : R.spectrum.parts v b = R.simple v a := by
  rcases b with ⟨b,hb⟩
  change A.entry a = b at h
  subst b
  exact R.decompose v a

private theorem deg_eq {b : Generator P} {a : I} (h : A.entry a = b.val) :
    b.val.degree = (D.rank a : ℕ) := by
  rw [← h]
  simp [LocalData.Simple.entry, Block.degree]

private theorem prescription [CompactSpace (Global.AdeleQuotient P.E)]
    (H : Places.{i,k,u,w,t} P A) (B : A.Assembled) (h : P.seed = A.param) :
    R.spectrum.Prescription := by
  have get (b : Generator P) : ∃ a, A.entry a = b.val :=
    (B.support b.val).mp (h ▸ b.property)
  have iso (v : InfinitePlace P.K) {b : Generator P} {a : I} (e : A.entry a = b.val)
      {x : Atom} (hx : x ∈ R.simple v a) (hu : ∀ d, x ∈ R.simple v d → d = a) :
      R.spectrum.Isolated v b x := by
    refine ⟨by rw [R.parts_eq v e]; exact hx, ?_⟩
    intro b' hx'
    obtain ⟨d,f⟩ := get b'
    rw [R.parts_eq v f] at hx'
    exact Subtype.ext (f.symm.trans ((congrArg A.entry (hu d hx')).trans e))
  refine ⟨?_,fun hm => (H.unitary (H.series.symm.trans hm)).complex,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨v,_⟩ := R.nonempty
    exact ⟨v,by rw [R.all]; exact Finset.mem_univ v⟩
  · intro b
    obtain ⟨a,e⟩ := get b
    rw [deg_eq e,H.degree]
    exact D.smaller a
  · intro b
    obtain ⟨a,e⟩ := get b
    rw [← e]
    simp only [dualBlock, LocalData.Simple.entry, A.fixed]
  · intro v _ b
    obtain ⟨a,e⟩ := get b
    rw [R.parts_eq v e]
    exact R.distinct v a
  · intro ha v _ b hdeg
    obtain ⟨a,e⟩ := get b
    rw [deg_eq e] at hdeg
    obtain ⟨p,hp,hu⟩ := R.ordinary (H.series.symm.trans ha) v a hdeg
    exact ⟨p,iso v e hp hu⟩
  · intro ha b hdeg
    obtain ⟨a,e⟩ := get b
    rw [deg_eq e] at hdeg
    obtain ⟨hs,v,_,hv,hu⟩ := R.mark (H.series.symm.trans ha) a hdeg
    refine ⟨?_,v,by rw [R.all]; exact Finset.mem_univ v,(R.parts_eq v e).trans hv,?_⟩
    · change A.typeOf b.val.m b.val.label = false
      rw [← e]
      exact (A.correct a).trans hs
    · intro b' hne
      obtain ⟨d,f⟩ := get b'
      rw [R.parts_eq v f]
      exact hu d (fun he => hne (Subtype.ext (f.symm.trans ((congrArg A.entry he).trans e))))
  · intro hm v _ b
    obtain ⟨a,e⟩ := get b
    obtain ⟨p,hp,hu⟩ := R.angular (H.series.symm.trans hm) v a
    exact ⟨p,iso v e hp hu⟩

variable {B : Signs I} {a b : I}

private theorem singleton (ha : B.Active a) (v : InfinitePlace P.K) {x : Atom}
    (hx : x ∈ R.simple v a) (hu : ∀ d, x ∈ R.simple v d → d = a) : R.Row B v {a} := by
  refine ⟨x,fun d => ?_⟩
  rw [Finset.mem_singleton]
  exact ⟨by rintro rfl; exact ⟨ha,hx⟩,fun h => hu d h.2⟩

private theorem single_all (ha : B.Active a) (h : D.series = .mok ∨ (D.rank a : ℕ) ≠ 1)
    (v : InfinitePlace P.K) : R.Row B v {a} := by
  cases e : D.series with
  | mok =>
    obtain ⟨_,hx,hu⟩ := R.angular e v a
    exact R.singleton ha v hx hu
  | arthur =>
    obtain ⟨_,hx,hu⟩ := R.ordinary e v a (h.resolve_left (by simp [e]))
    exact R.singleton ha v hx hu

private theorem single_base (ha : B.Active a) : ∃ v ∈ R.base, R.Row B v {a} := by
  by_cases h : D.series = .mok ∨ (D.rank a : ℕ) ≠ 1
  · obtain ⟨v,hv⟩ := R.nonempty
    exact ⟨v,hv,R.single_all ha h v⟩
  push Not at h
  have e : D.series = .arthur := by cases e : D.series <;> simp_all
  obtain ⟨_,v,hv,hs,hu⟩ := R.mark e a h.2
  refine ⟨v,hv,R.singleton (x := .line true) ha v (by rw [hs]; exact Multiset.mem_singleton_self _) ?_⟩
  exact fun d hd => by_contra fun ne => hu d ne hd

private theorem pair_base (ha : B.Active a) (hb : B.Active b) (ne : a ≠ b) :
    ∃ v ∈ R.base, (R.Row B v {a} ∧ R.Row B v {b}) ∨ R.Row B v {a,b} := by
  by_cases h : D.series = .mok ∨ (D.rank a : ℕ) ≠ 1
  · obtain ⟨v,hv,hr⟩ := R.single_base hb
    exact ⟨v,hv,.inl ⟨R.single_all ha h v,hr⟩⟩
  by_cases h' : D.series = .mok ∨ (D.rank b : ℕ) ≠ 1
  · obtain ⟨v,hv,hr⟩ := R.single_base ha
    exact ⟨v,hv,.inl ⟨hr,R.single_all hb h' v⟩⟩
  push Not at h h'
  have e : D.series = .arthur := by cases e : D.series <;> simp_all
  obtain ⟨v,hv,hpair⟩ := R.together e a b ne h.2 h'.2
  refine ⟨v,hv,.inr ⟨.line true,fun d => ?_⟩⟩
  rw [Finset.mem_insert, Finset.mem_singleton, hpair]
  refine ⟨fun hd => ⟨?_,hd⟩,And.right⟩
  rcases hd with rfl | rfl
  · exact ha
  · exact hb

private theorem covers {M : B.Presentation.{i,m}} (T : R.Packets.{i,k,u,w,m,l,j} M) :
    Signs.Covers T.packet := by
  have active (a : I) (h : B.z a = 1) : B.Active a := by
    by_contra hn
    simp [Signs.z, hn] at h
  apply (weakPacket B M M).2 T.packet
  exact ⟨{
    base := R.base
    rows := fun v => {r | R.Row B v r}
    scalar := T.scalar
    single := fun _ h => R.single_base h
    pair := fun a b e ha hb => R.pair_base (active a ha) (active b hb) e
    separates := T.separates
    trivial := T.trivial
    copy := T.copy
    same := T.same }⟩

end Infinity

theorem weakGlobalization : WeakGlobalizationStatement.{i,k,u,w,t,s,m,r,n,l,j} := by
  intro I _ W _ _ D P _ A H R
  have B := weakAssembly D A
  refine ⟨B, weakPlaces D P A H, ?_, ?_⟩
  · intro h
    have hp := R.prescription H B h
    exact ⟨hp,weakFamily R.spectrum hp⟩
  · intro G M U L
    exact ⟨Signs.identifies G U, Signs.identifies M L, weakComponents D.signs G M U L,
      fun T => R.covers T, fun _ T => R.covers T⟩

end Langlands.Endoscopy.Tempered.WeakGlobalization
