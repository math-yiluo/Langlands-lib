import Langlands.Endoscopy.CoTempered.HNTChains

/-! # Derivative chains from comparison on one cuspidal line -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.MoeglinWaldspurger MixedPoints HNTRuns HNTChains
open scoped Classical
universe u v w t j
namespace HNTChains
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
  {ρ : T.CuspidalDatum.{max u v,u}} {x : ℝ} {W : Type w} {S : DerivativeSystem.{w,t} W} {b : W}

private theorem plain (hp : MixedPointsStatement.{u,v}) (a : Multisegment) (y : ℤ) :
    Highest.{u,v} F T ρ x a y (unmatched a y).card (leftDerivative a y) := by
  intro i j π π'
  simpa only [doubled, add_zero] using (hp F T ρ x a (y+1) 0).1 y (by omega) π π'

private theorem strings (hp : MixedPointsStatement.{u,v}) (hS : S.Criterion)
    {ok : ℕ → Prop} (L : Link.{u,v,w,t} F T ρ x S b ok) {k : ℕ} (hk : 0 < k)
    (l d : ℕ) (y : ℤ) (a : Multisegment) (σ : S.Rep) (ha : L.rel a σ)
    (hd : 2*l ≤ d) (hx : 2 * (x + (y : ℝ)) + (d : ℝ) = 1)
    (hall : ∀ e, d - 2*l < e → e ≤ d → ok e)
    (ht : 0 < l → (S.param σ).count (b,d) = k)
    (hg : ∀ e, d - 2*l < e → e < d → (b,e) ∉ S.param σ) :
    (S.chain b d l σ ≠ none → Orders k l a y) ∧
    (Run.{u,v} F T ρ x k l a y → S.chain b d l σ ≠ none) := by
  induction l generalizing d y a σ with
  | zero => exact ⟨fun _ => trivial, fun _ => by simp [DerivativeSystem.chain_zero]⟩
  | succ l ih =>
    have ho := hall d (by omega) le_rfl
    have h2 : 2 ≤ d := by omega
    have hc := ht (by omega)
    have hm : (b,d) ∈ S.param σ := Multiset.count_pos.mp (hc.symm ▸ hk)
    have next (a' : Multisegment) (σ' : S.Rep) (hr : L.rel a' σ') (hs : S.deriv b d σ = some σ') :
        (S.chain b (d-2) l σ' ≠ none → Orders k l a' (y+1)) ∧
        (Run.{u,v} F T ρ x k l a' (y+1) → S.chain b (d-2) l σ' ≠ none) := by
      have hparam := hS.param_deriv _ _ _ _ h2 hm hs
      apply ih _ _ _ _ hr (by omega)
      · rw [Nat.cast_sub h2]
        push_cast
        linarith
      · exact fun e he he' => hall e (by omega) (by omega)
      · intro hl
        have hpred := hg (d-2) (by omega) (by omega)
        have hne : (b,d-2) ∉ (S.param σ).filter (· ≠ (b,d)) :=
          fun h => hpred (Multiset.mem_filter.mp h).1
        rw [hparam, lowerBlocks, ite_eq_left (by omega), Multiset.count_add,
          Multiset.count_eq_zero.mpr hne, zero_add, Multiset.count_replicate_self, hc]
      · intro e he he'
        rw [hparam, mem_lowerBlocks]
        rintro (⟨hh,_⟩ | ⟨_,_,hh⟩)
        · exact hg _ (by omega) (by omega) hh
        · have := congrArg Prod.snd hh
          simp at this
          omega
    constructor
    · intro hn
      rw [DerivativeSystem.chain_succ] at hn
      obtain ⟨σ', hs⟩ : ∃ σ', S.deriv b d σ = some σ' := by
        cases h : S.deriv b d σ with
        | some z => exact ⟨z,rfl⟩
        | none => simp [h] at hn
      rw [hs, Option.bind_some] at hn
      obtain ⟨htop, hrest⟩ := (L.step _ _ ha y d ho h2 hx _ _ (plain hp a y)).2 hm
      exact ⟨(htop.mp (by simp [hs])).trans hc, (next _ _ (hrest _ hs) hs).1 hn⟩
    · rintro ⟨a',hhead,hrr⟩
      obtain ⟨htop,hrest⟩ := (L.step _ _ ha y d ho h2 hx k a' hhead).2 hm
      have hn := htop.mpr hc.symm
      obtain ⟨σ', hs⟩ := Option.ne_none_iff_exists'.mp hn
      rw [DerivativeSystem.chain_succ, hs]
      exact (next _ _ (hrest _ hs) hs).2 hrr

end HNTChains

/-- Transfer the two derivative runs, then specialize at the two neighbors. -/
theorem hntChains : HNTChainsStatement.{u,v,w,t,j} := by
  intro hp hr p inst F T ρ x W S hS
  have general : (∀ (b : W) (n : ℕ) (σ τ : S.Rep) (a : Multisegment) (c : ℤ), 0 < n →
      2 * (x + (c : ℝ)) + (n : ℝ) = 1 →
      S.param τ = S.param σ + Multiset.replicate 2 (b,n) →
      (∀ (l : ℕ) (L : Link.{u,v,w,t} F T ρ x S b (fun d => n < d ∧ d ≤ n + 2*l)),
        L.rel a σ → L.rel (a + doubled c (n/2)) τ →
        (b,n+2*l) ∈ S.param σ →
        (∀ d, n < d → d < n + 2*l → (b,d) ∉ S.param σ) →
        S.chain b (n+2*l) l σ ≠ none → S.chain b (n+2*l) l τ ≠ none) ∧
      (∀ l ≤ n/2, ∀ L : Link.{u,v,w,t} F T ρ x S b (fun d => n - 2*l < d),
        L.rel a σ → L.rel (a + doubled c (n/2)) τ →
        (∀ d, n - 2*l < d → (b,d) ∉ S.param σ) → S.chain b n l τ ≠ none)) := by
    intro b n σ τ a c hn hx hτ
    constructor
    · intro l L ho ha hm hgap hchain
      have hk := Multiset.count_pos.mpr hm
      have hy : 2 * (x + ((c-(l:ℤ) : ℤ) : ℝ)) + ((n + 2*l : ℕ) : ℝ) = 1 := by
        push_cast
        linarith
      have hold := (HNTChains.strings hp hS L hk l (n+2*l) _ _ _ ho (by omega) hy
        (fun e he he' => ⟨by omega, he'⟩) (fun _ => rfl) (fun e he he' => hgap e (by omega) he')).1 hchain
      have hadd := (hr hp F T ρ x a c (n/2)).1 _ _ _ (by omega) hold
      refine (HNTChains.strings hp hS L hk l (n+2*l) _ _ _ ha (by omega) hy
        (fun e he he' => ⟨by omega, he'⟩) ?_ ?_).2 hadd
      · intro hl
        have hrep : (b,n+2*l) ∉ Multiset.replicate 2 (b,n) := by simp [hl.ne']
        rw [hτ, Multiset.count_add, Multiset.count_eq_zero.mpr hrep, add_zero]
      · intro e he he'
        have hne : e ≠ n := by omega
        simp [hτ, hgap e (by omega) he', hne]
    · intro l hl L ho ha hgap
      have hvan : ∀ y : ℤ, y < c + (l:ℤ) → unmatched a y = 0 := by
        intro y hy
        let e := ((n : ℤ) - 2*(y-c)).toNat
        have he : n - 2*l < e := by unfold e; omega
        have h2 : 2 ≤ e := by unfold e; omega
        have hy' : 2 * (x + (y : ℝ)) + (e : ℝ) = 1 := by
          have hcast : (e : ℝ) = (n : ℝ) - 2*((y : ℝ)-(c : ℝ)) := by
            exact_mod_cast (show (e : ℤ) = (n : ℤ) - 2*(y-c) by unfold e; omega)
          rw [hcast]
          linarith
        have hbound := (L.step a σ ho y e he h2 hy' _ _ (HNTChains.plain hp a y)).1
        rw [Multiset.count_eq_zero.mpr (hgap _ he)] at hbound
        exact Multiset.card_eq_zero.mp (by omega)
      have hadd := (hr hp F T ρ x a c (n/2)).2 _ hl hvan
      refine (HNTChains.strings hp hS L (show 0 < 2 by decide) l n c _ _ ha
        (by omega) hx (fun _ he _ => he) ?_ ?_).2 hadd
      · intro hpos
        rw [hτ, Multiset.count_add, Multiset.count_eq_zero.mpr (hgap n (by omega)),
          Multiset.count_replicate_self, zero_add]
      · intro e he he'
        simp [hτ, hgap e he, he'.ne]
  refine ⟨general, ?_⟩
  intro A H hbranch
  have both (π : A.Summand) (hπ : A.IsHNT π) :=
    general A.b A.n A.σ₀ (A.dual π) H.a H.c A.n_pos H.offset (by rw [A.param, A.param₀])
  refine ⟨?_, ?_, hbranch⟩
  · intro π hπ hU hlt hchain
    obtain ⟨hm, _, hmin⟩ := upperNeighbor_spec (upperLengths_nonempty_iff.mpr hU)
    change (A.b,A.dUp) ∈ A.φ₀ at hm
    change ∀ e, (A.b,e) ∈ A.φ₀ → A.n ≤ e → A.dUp ≤ e at hmin
    obtain ⟨l, hl⟩ := (Nat.even_sub hlt.le).mpr (A.parity _ hm)
    have hq : (A.dUp-A.n)/2 = l := by omega
    have he : A.dUp = A.n + 2*l := by omega
    rw [hq, he] at hchain ⊢
    let L : Link.{u,v,w,t} F T ρ x S A.b (fun d => A.n < d ∧ d ≤ A.n + 2*l) :=
      ⟨H.L.rel, fun a σ ha y d _ => H.L.step a σ ha y d trivial⟩
    refine (both π hπ).1 l L H.old (H.added π hπ) (by rw [A.param₀, ← he]; exact hm) ?_ hchain
    intro d hd hd' hm'
    rw [A.param₀] at hm'
    have := hmin d hm' hd.le
    omega
  · intro π hπ hU
    let l := (A.n-A.dLow)/2
    let L : Link.{u,v,w,t} F T ρ x S A.b (fun d => A.n - 2*l < d) :=
      ⟨H.L.rel, fun a σ ha y d _ => H.L.step a σ ha y d trivial⟩
    refine (both π hπ).2 l (by unfold l; omega) L H.old (H.added π hπ) ?_
    intro d hd hm
    rw [A.param₀] at hm
    have hlt : d < A.n := lt_of_not_ge fun h => hU ⟨d,hm,h⟩
    have hmax : d ≤ A.dLow := (lowerNeighbor_spec
      (lowerLengths_nonempty_iff.mpr ⟨d,hm,hlt⟩)).2.2 d hm hlt
    unfold l at hd
    omega

end Langlands.Endoscopy.CoTempered
