import Langlands.AlgebraicGeometry.SpecializationChainDimension
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.Spectrum.Prime.LTSeries

/-! # Specialization chains from prime chains in local rings of a scheme -/

open CategoryTheory Topology AlgebraicGeometry IsLocalRing

namespace Langlands.AlgebraicGeometry.SpecializationChain

variable {X : Scheme}

/-- A point of `Spec 𝒪_{X,x}` lies over the basic open set of a global section `f` exactly
when the germ of `f` at `x` is not in the corresponding prime ideal. -/
theorem fromSpecStalk_mem_basicOpen_iff (x : X) (f : Γ(X, ⊤))
    (q : PrimeSpectrum (X.presheaf.stalk x)) :
    X.fromSpecStalk x q ∈ X.basicOpen f ↔ X.presheaf.germ ⊤ x trivial f ∉ q.asIdeal := by
  change q ∈ (X.fromSpecStalk x) ⁻¹ᵁ X.basicOpen f ↔ _
  rw [Scheme.preimage_basicOpen_top, Scheme.fromSpecStalk_appTop]
  have hid : (Spec (X.presheaf.stalk x)).presheaf.map (homOfLE (le_top (a := ⊤))).op = 𝟙 _ := by
    rw [show (homOfLE (le_top (a := (⊤ : (Spec (X.presheaf.stalk x)).Opens)))) = 𝟙 _ from
      rfl, op_id]
    exact (Spec (X.presheaf.stalk x)).presheaf.map_id _
  rw [hid, Category.comp_id, CommRingCat.comp_apply, basicOpen_eq_of_affine]
  exact PrimeSpectrum.mem_basicOpen _ _

/-- If the local ring of `X` at `x` has Krull dimension at least `m`, then there is a strict
chain of `m + 1` points of `X` starting at `x`, each a proper generization of the previous one. -/
theorem exists_chain_of_le_ringKrullDim_stalk (x : X) {m : ℕ}
    (h : (m : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x)) :
    ∃ c : Fin (m + 1) → X, c 0 = x ∧ (∀ i : Fin m, c i.succ ⤳ c i.castSucc) ∧
      ∀ i : Fin m, c i.succ ≠ c i.castSucc := by
  have hh : ((m : ℕ∞) : WithBot ℕ∞) ≤ (Order.height (⊤ : PrimeSpectrum (X.presheaf.stalk x)) :
      WithBot ℕ∞) := by
    rw [Order.height_top_eq_krullDim]
    exact h
  obtain ⟨p, hlast, hlen⟩ := Order.exists_series_of_le_height (⊤ : PrimeSpectrum _)
    (WithBot.coe_le_coe.mp hh)
  obtain ⟨len, P, hP⟩ := p
  dsimp only at hlen
  subst hlen
  have hinj := (X.fromSpecStalk x).isEmbedding.injective
  refine ⟨fun i => X.fromSpecStalk x (P i.rev), ?_, fun i => ?_, fun i => ?_⟩
  · change X.fromSpecStalk x (P (Fin.last _)) = x
    have hl : P (Fin.last _) = closedPoint (X.presheaf.stalk x) := hlast
    rw [hl, Scheme.fromSpecStalk_closedPoint]
  · dsimp only
    rw [Fin.rev_succ, Fin.rev_castSucc]
    exact ((PrimeSpectrum.le_iff_specializes _ _).mp (hP i.rev).le).map
      (X.fromSpecStalk x).continuous
  · dsimp only
    rw [Fin.rev_succ, Fin.rev_castSucc]
    exact fun he => (show P i.rev.castSucc < P i.rev.succ from hP i.rev).ne (hinj he)

/-- The principal ideal theorem as a statement about specialization chains: let `z` be a point
of `X` with Noetherian local ring, `f` a global section vanishing at `z`, and
`c 0 = z, c 1, …, c (m + 1)` a strict chain of generizations. Then there is a strict chain
`y 0 = z, y 1, …, y m` of generizations of `z`, all specializations of `c (m + 1)` and all in
the zero locus of `f`. -/
theorem exists_chain_in_zeroLocus (z : X) [IsNoetherianRing (X.presheaf.stalk z)]
    (f : Γ(X, ⊤)) (hz : z ∉ X.basicOpen f) {m : ℕ} (c : Fin (m + 2) → X) (hc0 : c 0 = z)
    (hspec : ∀ i : Fin (m + 1), c i.succ ⤳ c i.castSucc)
    (hne : ∀ i : Fin (m + 1), c i.succ ≠ c i.castSucc) :
    ∃ y : Fin (m + 1) → X, y 0 = z ∧ (∀ i, y i ∉ X.basicOpen f) ∧
      (∀ i, c (Fin.last _) ⤳ y i) ∧ (∀ i : Fin m, y i.succ ⤳ y i.castSucc) ∧
      ∀ i : Fin m, y i.succ ≠ y i.castSucc := by
  set φ := X.fromSpecStalk z
  have hemb : IsEmbedding φ := φ.isEmbedding
  -- every point of the chain specializes to `z`
  have hcz : ∀ i, c i ⤳ z := by
    intro i
    induction i using Fin.induction with
    | zero => rw [hc0]
    | succ i ih => exact (hspec i).trans ih
  have hrange : ∀ i, ∃ P : PrimeSpectrum (X.presheaf.stalk z), φ P = c i := by
    intro i
    have : c i ∈ Set.range φ := by
      rw [Scheme.range_fromSpecStalk]
      exact hcz i
    exact this
  choose P hP using hrange
  have hP0 : P 0 = closedPoint (X.presheaf.stalk z) := by
    apply hemb.injective
    rw [hP, hc0, Scheme.fromSpecStalk_closedPoint]
  have hPlt : ∀ i : Fin (m + 1), P i.succ < P i.castSucc := by
    intro i
    have h1 : P i.succ ⤳ P i.castSucc :=
      hemb.specializes_iff.mp (by rw [hP, hP]; exact hspec i)
    refine lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).mpr h1) ?_
    intro he
    exact hne i (by rw [← hP, ← hP, he])
  -- the increasing prime chain `P (m + 1) < ⋯ < P 0 = 𝔪`
  let p : LTSeries (PrimeSpectrum (X.presheaf.stalk z)) :=
    ⟨m + 1, fun k => P k.rev, fun k => by
      change P k.castSucc.rev < P k.succ.rev
      rw [Fin.rev_castSucc, Fin.rev_succ]
      exact hPlt k.rev⟩
  have hgerm : X.presheaf.germ ⊤ z trivial f ∈ p.last.asIdeal := by
    change _ ∈ (P (Fin.last (m + 1)).rev).asIdeal
    rw [Fin.rev_last, hP0]
    change _ ∈ maximalIdeal _
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rwa [Scheme.mem_basicOpen_top] at hz
  obtain ⟨q, hq1, hlen, hhead, hlast⟩ := PrimeSpectrum.exist_ltSeries_mem_one_of_mem_last p hgerm
  obtain ⟨len, Q, hQ⟩ := q
  dsimp only at hlen hq1
  change m + 1 = len at hlen
  subst hlen
  have hQmono : Monotone Q := Fin.monotone_iff_le_succ.mpr fun k => (hQ k).le
  have hhead' : Q 0 = P (Fin.last _) := by
    have := hhead.symm
    change Q 0 = P (0 : Fin (m + 2)).rev at this
    rwa [Fin.rev_zero] at this
  have hlast' : Q (Fin.last _) = closedPoint _ := by
    have := hlast.symm
    change Q (Fin.last _) = P (Fin.last (m + 1)).rev at this
    rwa [Fin.rev_last, hP0] at this
  refine ⟨fun i => φ (Q i.rev.succ), ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · change φ (Q (Fin.rev 0).succ) = z
    rw [Fin.rev_zero, Fin.succ_last, hlast']
    exact Scheme.fromSpecStalk_closedPoint
  · rw [fromSpecStalk_mem_basicOpen_iff, not_not]
    exact hQmono (by rw [Fin.le_iff_val_le_val, Fin.val_one, Fin.val_succ]; omega) hq1
  · rw [← hP, ← hhead']
    exact ((PrimeSpectrum.le_iff_specializes _ _).mp (hQmono (Fin.zero_le _))).map φ.continuous
  · dsimp only
    rw [Fin.rev_succ, Fin.rev_castSucc, Fin.succ_castSucc]
    exact ((PrimeSpectrum.le_iff_specializes _ _).mp
      (show Q i.rev.succ.castSucc < Q i.rev.succ.succ from hQ _).le).map φ.continuous
  · dsimp only
    rw [Fin.rev_succ, Fin.rev_castSucc, Fin.succ_castSucc]
    exact fun he => (show Q i.rev.succ.castSucc < Q i.rev.succ.succ from hQ _).ne
      (hemb.injective he)

end Langlands.AlgebraicGeometry.SpecializationChain
