import Langlands.Stabilization.Geometric.UnramifiedEllipticExpansion

/-!
# Proof of the regrouping of the elliptic expansions
-/

noncomputable section

open Langlands.Global

universe u v w r

namespace Langlands.Stabilization.Geometric

/-- A finite sum over a set containing the support of the summand is the sum over all indices. -/
theorem finsum_mem_eq_finsum_of_support_subset {α : Type*} (f : α → ℂ) {s : Set α}
    (h : Function.support f ⊆ s) : ∑ᶠ i ∈ s, f i = ∑ᶠ i, f i := by
  exact (finsum_mem_inter_support_eq' f s Set.univ fun x hx =>
    ⟨fun _ => trivial, fun _ => h hx⟩).trans (finsum_mem_univ f)

/-- Regrouping a finite sum over a set `s` of basis elements, all of whose relevant members are
single-index products `φ a b`, into an iterated sum. -/
theorem finsum_regroup_products {A B Γ : Type*} (φ : A → B → Γ)
    (hφ : Function.Injective fun p : A × B => φ p.1 p.2)
    (s : Set Γ) (c w : Γ → ℂ) (x : A → ℂ) (y : B → ℂ)
    (hc : ∀ g, c g ≠ 0 → g ∈ s)
    (hcov : ∀ g ∈ s, (∀ a b, φ a b ≠ g) → w g = 0)
    (hw : ∀ a b, w (φ a b) = x a * y b)
    (hfin : {g | g ∈ s ∧ c g * w g ≠ 0}.Finite) :
    ∑ᶠ g ∈ s, c g * w g =
      ∑ᶠ a ∈ {a | ∃ b, φ a b ∈ s},
        (∑ᶠ b ∈ {b | ∃ a', φ a' b ∈ s}, c (φ a b) * y b) * x a := by
  set T : Γ → ℂ := fun g => c g * w g with hT
  have hsuppT : Function.support T ⊆ s := fun g hg => hc g (left_ne_zero_of_mul hg)
  have hsuppR : Function.support T ⊆ Set.range (fun p : A × B => φ p.1 p.2) := by
    intro g hg
    by_contra hr
    apply hg
    have h0 : w g = 0 := hcov g (hsuppT hg) (fun a b h => hr ⟨(a, b), h⟩)
    simp [T, h0]
  have hfinT : (Function.support T).Finite :=
    hfin.subset (fun g hg => ⟨hsuppT hg, hg⟩)
  have hfin2 : (Function.support fun p : A × B => T (φ p.1 p.2)).Finite :=
    hfinT.preimage hφ.injOn
  have hL : ∑ᶠ g ∈ s, c g * w g = ∑ᶠ p : A × B, T (φ p.1 p.2) := by
    rw [show (∑ᶠ g ∈ s, c g * w g) = ∑ᶠ g ∈ s, T g from rfl,
      finsum_mem_eq_finsum_of_support_subset T hsuppT,
      ← finsum_mem_eq_finsum_of_support_subset T hsuppR,
      finsum_mem_range hφ]
  rw [hL, finsum_curry _ hfin2]
  have hsuppA : (Function.support fun a =>
      (∑ᶠ b ∈ {b | ∃ a', φ a' b ∈ s}, c (φ a b) * y b) * x a) ⊆ {a | ∃ b, φ a b ∈ s} := by
    intro a ha
    have hne : (∑ᶠ b ∈ {b | ∃ a', φ a' b ∈ s}, c (φ a b) * y b) ≠ 0 :=
      left_ne_zero_of_mul ha
    by_contra hnot
    apply hne
    have h0 : ∀ b, c (φ a b) * y b = 0 := by
      intro b
      by_contra hb
      exact hnot ⟨b, hc _ (left_ne_zero_of_mul hb)⟩
    simp [h0]
  rw [finsum_mem_eq_finsum_of_support_subset _ hsuppA]
  refine finsum_congr fun a => ?_
  have hsuppB : (Function.support fun b => c (φ a b) * y b) ⊆ {b | ∃ a', φ a' b ∈ s} :=
    fun b hb => ⟨a, hc _ (left_ne_zero_of_mul hb)⟩
  rw [finsum_mem_eq_finsum_of_support_subset _ hsuppB, finsum_mul]
  refine finsum_congr fun b => ?_
  simp only [T, hw]
  ring

/-- A coefficient sum `Σ_{b ∈ K} c(φ a b) y(b)` with `c` supported on `s` vanishes unless
`φ a b ∈ s` for some `b`. -/
theorem exists_mem_of_finsum_ne_zero {A B Γ : Type*} (φ : A → B → Γ) (s : Set Γ) (c : Γ → ℂ)
    (y : B → ℂ) (hc : ∀ g, c g ≠ 0 → g ∈ s) (K : Set B) (a : A)
    (ha : ∑ᶠ b ∈ K, c (φ a b) * y b ≠ 0) : ∃ b, φ a b ∈ s := by
  by_contra hnot
  apply ha
  have h0 : ∀ b, c (φ a b) * y b = 0 := by
    intro b
    by_contra hb
    exact hnot ⟨b, hc _ (left_ne_zero_of_mul hb)⟩
  simp [h0]

/-- A finite sum over `s` equals the sum over any superset `t` when the summand is supported
in `s`. -/
theorem finsum_mem_superset {α : Type*} (F : α → ℂ) {s t : Set α}
    (hF : Function.support F ⊆ s) (hst : s ⊆ t) : ∑ᶠ i ∈ s, F i = ∑ᶠ i ∈ t, F i := by
  rw [finsum_mem_eq_finsum_of_support_subset F hF,
    finsum_mem_eq_finsum_of_support_subset F (hF.trans hst)]

/-- STF I, (8.8): the endoscopic elliptic expansion on `S` at `f ⊗ u` regroups. -/
theorem endoscopicEllipticRegrouping : EndoscopicEllipticRegroupingStatement.{u,v,w,r} := by
  intro F _ _ G Z ζ _ V S TV DV TS DS P I C hc
  have hsupp : ∀ (u : P.tests) (e : DV.Γ), I.aEndEllS C u e ≠ 0 →
      e ∈ I.ellipticPreimage C := fun u e he =>
    exists_mem_of_finsum_ne_zero I.product C.ΓEell C.aEndEll (P.unramifiedOrbital u) hc _ e he
  refine ⟨hsupp, fun u f horb hnon hfin E hE => ?_⟩
  have hw : ∀ e k, DS.invariant (I.product e k) (P.tensor f u) =
      DV.invariant e f * P.unramifiedOrbital u k := by
    intro e k
    have := P.pair_apply e k f u
    rw [I.pair_eq, Finsupp.sum_single_index (by simp), one_mul] at this
    exact this
  have horbprod : ∀ c k, DS.orbital (P.productClass c k) = I.product (DV.orbital c) k := by
    intro c k
    have h1 := P.pair_orbital c k
    rw [I.pair_eq] at h1
    exact ((Finsupp.single_left_inj one_ne_zero).mp h1).symm
  have hcov : ∀ e' ∈ C.ΓEell, (∀ e k, I.product e k ≠ e') →
      DS.invariant e' (P.tensor f u) = 0 := by
    intro e' he' hne
    by_cases hr : e' ∈ Set.range DS.orbital
    · obtain ⟨c', rfl⟩ := hr
      by_cases hd : Disjoint (TS.support (P.tensor f u)) c'.val
      · exact DS.orbitalSupport c' _ hd
      · obtain ⟨c, k, rfl⟩ := horb c' he' hd
        exact absurd (horbprod c k).symm (hne _ _)
    · exact hnon e' he' hr hne
  rw [finsum_regroup_products I.product I.product_injective C.ΓEell C.aEndEll
    (fun e => DS.invariant e (P.tensor f u)) (fun e => DV.invariant e f)
    (fun k => P.unramifiedOrbital u k) hc hcov hw hfin]
  exact finsum_mem_superset (fun e => I.aEndEllS C u e * DV.invariant e f)
    (fun e he => hsupp u e (left_ne_zero_of_mul he)) hE

/-- STF I, (8.9): the stable elliptic expansion on `S` at `f ⊗ u` regroups. -/
theorem stableEllipticRegrouping : StableEllipticRegroupingStatement.{u,v,w,r} := by
  intro F _ _ G Z ζ _ V S TV DV TS DS P I C h hc
  have hsupp : ∀ (u : P.tests) (d : DV.ΔE), I.bEllS C h u d ≠ 0 →
      d ∈ I.stablePreimage C := fun u d hd =>
    exists_mem_of_finsum_ne_zero I.productE C.ΔEell (C.bEll h) (I.stableUnramifiedOrbital u)
      hc _ d hd
  refine ⟨hsupp, fun u f hcov hfin D hD => ?_⟩
  have hw : ∀ d l, DS.endoscopic (I.productE d l) (P.tensor f u) =
      DV.endoscopic d f * I.stableUnramifiedOrbital u l :=
    fun d l => I.productE_apply d l f u
  rw [finsum_regroup_products I.productE I.productE_injective C.ΔEell (C.bEll h)
    (fun d => DS.endoscopic d (P.tensor f u)) (fun d => DV.endoscopic d f)
    (fun l => I.stableUnramifiedOrbital u l) hc hcov hw hfin]
  exact finsum_mem_superset (fun d => I.bEllS C h u d * DV.endoscopic d f)
    (fun d hd => hsupp u d (left_ne_zero_of_mul hd)) hD

/-- STF I, (8.8) and (8.9): both elliptic expansions on `S` at `f ⊗ u` regroup. -/
theorem ellipticExpansionRegrouping : EllipticExpansionRegroupingStatement.{u,v,w,r} :=
  ⟨endoscopicEllipticRegrouping, stableEllipticRegrouping⟩

end Langlands.Stabilization.Geometric
