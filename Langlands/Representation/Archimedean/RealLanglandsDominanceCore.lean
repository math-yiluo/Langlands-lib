import Langlands.Representation.Archimedean.RealLanglandsDominanceClasses
import Langlands.Representation.Archimedean.RealLanglandsDominanceTransfer
import Langlands.Representation.Archimedean.RealLeviDensity
import Langlands.Representation.Archimedean.RealTieClasses
import Langlands.Representation.Archimedean.RealTemperedIrreducibleProof
import Langlands.Representation.Archimedean.RealLeviChartIntegrable
import Langlands.Representation.Archimedean.RealLeviParabolicIntegration
import Langlands.Representation.Archimedean.RealStandardCentralExponent

/-!
# Comparison of the exponents of two presentations of a constituent

Let `W` be a `(𝔤, K)`-stable subspace of the `O(N)`-finite standard module `X(ds)`, `q : W → V`
a `(𝔤, K)`-subquotient map onto an irreducible `(𝔤, K)`-module `V`, and `p : X(es) → V` a
nonzero intertwiner from the standard module of `es`. Let `es = flat dss` be cut into classes on
which the real block exponents are constant and strictly decrease from a class to a later one,
with sizes `sz`. This module compares the block exponents `t^ds` and `t^es` of the positions:

* `exists_lower_transfer`: there are `u` in the `O(N)`-finite dual principal series of `ds` and
  `w ∈ W` whose matrix coefficients at the central scalings `d_{m+1}` of the classes are at
  least a positive multiple of `(m + 1)^{scaleExponent sz t^es}` for all large `m : ℕ`;
* `weighted_le`: if `ds` has rank `N` and `t^ds` is nonincreasing in the position (as for a
  Langlands ordered list), `∑_p cls(p) (t^ds_p - t^es_p) ≤ 0`;
* `not_forall_eq`: if `ds = flat dss'` is cut into tie classes of the same sizes and `W` is
  proper, `t^ds` and `t^es` differ at some position;
* `sum_blockExponent_eq`: the sums of `t^ds` and `t^es` over all positions agree.
-/

noncomputable section

open MeasureTheory Filter Topology Finset

open scoped TensorProduct Matrix.Norms.Operator

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RealLanglandsDominance

open Langlands.LocalFactor.Archimedean RealInducedStandardBound RealLeviChart RealLeviSlices
  RealTieClasses GramFormula RealLeviDuality RealStrictCharacterLanglandsQuotient
  PartialJacquet RealPrincipalSeriesDuality

attribute [local instance] measurableSpaceK

/-! ## Tie classes -/

section Ties

variable {c : ℕ} {dss : Fin c → List RealBlock}

/-- The position block exponents of `flat dss` are constant on the blocks of `Q`. -/
theorem const_of_tieClasses
    (heq : ∀ i, ∀ x ∈ dss i, ∀ y ∈ dss i, realBlockExponent x = realBlockExponent y) :
    ∀ p q : Fin (∑ i, RealLeviSlices.sz dss i),
      cls (RealLeviSlices.sz dss) p = cls (RealLeviSlices.sz dss) q →
        realPositionBlockExponent (flat dss) p = realPositionBlockExponent (flat dss) q := by
  intro p q h
  obtain ⟨x, hx, ex⟩ := exists_mem_flat dss p
  obtain ⟨y, hy, ey⟩ := exists_mem_flat dss q
  rw [ex, ey]
  rw [h] at hx
  exact heq _ x hx y hy

/-- Nonempty classes have positive size. -/
theorem sz_pos (hne : ∀ i, dss i ≠ []) (i : Fin c) : 0 < RealLeviSlices.sz dss i := by
  obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil (hne i)
  change 0 < realRank (dss i)
  rw [hb, realRank_cons]
  cases b <;> simp [RealBlock.rank]

end Ties

/-! ## The two sides of the comparison -/

section Core

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **The lower bound through the presentation by `es`.** For `es = flat dss` cut into tie
classes of sizes `sz`, there are `u` in the `O(N)`-finite dual principal series of `ds` and
`w ∈ W` with `ε (m+1)^{scaleExponent sz t^es} ≤ |∫_{O(N)} u(κ d_{m+1}) w(κ) dκ|` for large `m`. -/
theorem exists_lower_transfer {c : ℕ} {sz : Fin c → ℕ} {ds es : List RealBlock}
    {dss : Fin c → List RealBlock} (hflat : flat dss = es) (hsz : RealLeviSlices.sz dss = sz)
    (heq : ∀ i, ∀ x ∈ dss i, ∀ y ∈ dss i, realBlockExponent x = realBlockExponent y)
    (hlt : ∀ i j : Fin c, i < j → ∀ x ∈ dss i, ∀ y ∈ dss j,
      realBlockExponent y < realBlockExponent x)
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin (∑ i, sz i)) ℝ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin (∑ i, sz i)) (Fin (∑ i, sz i)) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hirr : IsIrreducibleGKModule ρ π)
    {W : Submodule ℂ (StdSpace (∑ i, sz i) ds)}
    (hW : IsGKSubmodule (realStandardRep (∑ i, sz i) ds) (realStandardLie (∑ i, sz i) ds) W)
    {q : W →ₗ[ℂ] V} (hq : IsGKSubquotientMap ρ π hW q)
    {p : StdSpace (∑ i, sz i) es →ₗ[ℂ] V} (hp0 : p ≠ 0)
    (hp : IsRealStandardIntertwiner (∑ i, sz i) ρ π es p) :
    ∃ u : DualSpace (∑ i, sz i) ds, ∃ w ∈ W, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop,
      ε * ((m : ℝ) + 1) ^ scaleExponent sz (realPositionBlockExponent es) ≤
        ‖∫ κ, (u : Langlands.GeneralLinear (∑ i, sz i) ℝ → ℂ)
            ((κ : Langlands.GeneralLinear (∑ i, sz i) ℝ) * scaleGL sz (cast_add_one_pos m)) *
          (w : Langlands.GeneralLinear (∑ i, sz i) ℝ → ℂ) κ ∂haarK (∑ i, sz i)‖ := by
  subst hflat hsz
  have hanti := anti_of_tieClasses heq hlt
  have hstrict := strict_of_tieClasses hlt
  have hX := irreducible_cl realTemperedStandardIrreducible heq
  obtain ⟨φ, hφ, h0, hh0, hθ⟩ := realLeviWitness realLeviChartIntegrable c dss hanti hstrict hX
  have hK := hp.isGKSubmodule_ker
  have hne : LinearMap.ker p ≠ ⊤ := fun h => hp0 (LinearMap.ker_eq_top.mp h)
  obtain ⟨z, hz, hzann, hprod⟩ :=
    realLeviDensity c dss hX φ hφ (LinearMap.ker p) hK.1 hK.2 hne
  have hθz : RealLeviPairing.theta (slots (flat dss) (∑ i, RealLeviSlices.sz dss i)) z h0 ≠ 0 :=
    fun h => hθ z hz hprod h
  have hps := hp.surjective hirr hp0
  obtain ⟨u, w, hw, htr⟩ :=
    exists_transfer hW hq hp hps ⟨z, hz⟩ (fun x hx => hzann x hx) ⟨h0, hh0⟩
  obtain ⟨ε, hε, hlow⟩ := exists_lower realLeviChartIntegrable realLeviParabolicIntegration
    (realRank_flat dss) hanti hstrict hz hh0 hθz
  refine ⟨u, w, hw, ε, hε, hlow.mono fun m hm => ?_⟩
  rw [htr]
  rw [norm_scaleChar (isSignedPower (flat dss)) (cast_add_one_pos m), scaleExponent_re_flat]
    at hm
  exact hm

/-- **The weighted inequality.** If `ds` has rank `N` and its block exponents weakly decrease
in the position, then
`∑_p cls(p) (t^ds_p - t^es_p) ≤ 0`, by comparing the lower bound of `exists_lower_transfer` with
the upper bound `exists_upper_ds` for every `δ > 0`. -/
theorem weighted_le {c : ℕ} {sz : Fin c → ℕ} {ds es : List RealBlock}
    {dss : Fin c → List RealBlock} (hflat : flat dss = es) (hsz : RealLeviSlices.sz dss = sz)
    (heq : ∀ i, ∀ x ∈ dss i, ∀ y ∈ dss i, realBlockExponent x = realBlockExponent y)
    (hlt : ∀ i j : Fin c, i < j → ∀ x ∈ dss i, ∀ y ∈ dss j,
      realBlockExponent y < realBlockExponent x)
    (hds : realRank ds = ∑ i, sz i)
    (hanti : ∀ p q : Fin (∑ i, sz i), p ≤ q →
      realPositionBlockExponent ds q ≤ realPositionBlockExponent ds p)
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin (∑ i, sz i)) ℝ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin (∑ i, sz i)) (Fin (∑ i, sz i)) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hirr : IsIrreducibleGKModule ρ π)
    {W : Submodule ℂ (StdSpace (∑ i, sz i) ds)}
    (hW : IsGKSubmodule (realStandardRep (∑ i, sz i) ds) (realStandardLie (∑ i, sz i) ds) W)
    {q : W →ₗ[ℂ] V} (hq : IsGKSubquotientMap ρ π hW q)
    {p : StdSpace (∑ i, sz i) es →ₗ[ℂ] V} (hp0 : p ≠ 0)
    (hp : IsRealStandardIntertwiner (∑ i, sz i) ρ π es p) :
    ∑ p : Fin (∑ i, sz i), ((cls sz p : ℕ) : ℝ) *
      (realPositionBlockExponent ds p - realPositionBlockExponent es p) ≤ 0 := by
  obtain ⟨u, w, hw, ε, hε, hlow⟩ := exists_lower_transfer hflat hsz heq hlt hirr hW hq hp0 hp
  have hS : 0 ≤ ∑ p : Fin (∑ i, sz i), ((cls sz p : ℕ) : ℝ) * ((p : ℕ) : ℝ) :=
    Finset.sum_nonneg fun p _ => by positivity
  have key : ∀ δ : ℝ, 0 < δ → scaleExponent sz (realPositionBlockExponent es) ≤
      scaleExponent sz (realPositionBlockExponent ds) +
        δ * ∑ p : Fin (∑ i, sz i), ((cls sz p : ℕ) : ℝ) * ((p : ℕ) : ℝ) := by
    intro δ hδ
    obtain ⟨B, hB⟩ := exists_upper_ds realLeviChartIntegrable realLeviParabolicIntegration hds
      hanti u.2 (w : StdSpace (∑ i, sz i) ds).2 hδ
    have h := le_of_eventually_rpow hε ((hlow.and hB).mono fun m hm => hm.1.trans hm.2)
    rw [scaleExponent_sub] at h
    exact h
  have hle : scaleExponent sz (realPositionBlockExponent es) ≤
      scaleExponent sz (realPositionBlockExponent ds) := by
    refine le_of_forall_pos_le_add fun e he => ?_
    set S := ∑ p : Fin (∑ i, sz i), ((cls sz p : ℕ) : ℝ) * ((p : ℕ) : ℝ) with hSdef
    have h1 := key (e / (S + 1)) (by positivity)
    have h2 : e / (S + 1) * S ≤ e := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hdiff : scaleExponent sz (realPositionBlockExponent ds) -
      scaleExponent sz (realPositionBlockExponent es) =
      -∑ p : Fin (∑ i, sz i), ((cls sz p : ℕ) : ℝ) *
        (realPositionBlockExponent ds p - realPositionBlockExponent es p) := by
    unfold scaleExponent
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  linarith

/-- **Strictness.** If moreover `ds = flat dss'` is cut into tie classes of the same sizes and
`W` is proper, then the block exponents of `ds` and `es` differ at some position: otherwise the
limit pairing of `u` and `w ∈ W` vanishes (`RealReverseInduced.theta_eq_zero_of_mem`), so the
scaled matrix coefficients tend to `0`, against the lower bound. -/
theorem not_forall_eq {c : ℕ} {sz : Fin c → ℕ} {ds es : List RealBlock}
    {dssD dssE : Fin c → List RealBlock}
    (hflatD : flat dssD = ds) (hszD : RealLeviSlices.sz dssD = sz)
    (heqD : ∀ i, ∀ x ∈ dssD i, ∀ y ∈ dssD i, realBlockExponent x = realBlockExponent y)
    (hltD : ∀ i j : Fin c, i < j → ∀ x ∈ dssD i, ∀ y ∈ dssD j,
      realBlockExponent y < realBlockExponent x)
    (hflatE : flat dssE = es) (hszE : RealLeviSlices.sz dssE = sz)
    (heqE : ∀ i, ∀ x ∈ dssE i, ∀ y ∈ dssE i, realBlockExponent x = realBlockExponent y)
    (hltE : ∀ i j : Fin c, i < j → ∀ x ∈ dssE i, ∀ y ∈ dssE j,
      realBlockExponent y < realBlockExponent x)
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin (∑ i, sz i)) ℝ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin (∑ i, sz i)) (Fin (∑ i, sz i)) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hirr : IsIrreducibleGKModule ρ π)
    {W : Submodule ℂ (StdSpace (∑ i, sz i) ds)}
    (hW : IsGKSubmodule (realStandardRep (∑ i, sz i) ds) (realStandardLie (∑ i, sz i) ds) W)
    (hWtop : W ≠ ⊤)
    {q : W →ₗ[ℂ] V} (hq : IsGKSubquotientMap ρ π hW q)
    {p : StdSpace (∑ i, sz i) es →ₗ[ℂ] V} (hp0 : p ≠ 0)
    (hp : IsRealStandardIntertwiner (∑ i, sz i) ρ π es p) :
    ¬ ∀ l < ∑ i, sz i, realPositionBlockExponent es l = realPositionBlockExponent ds l := by
  intro hall
  obtain ⟨u, w, hw, ε, hε, hlow⟩ :=
    exists_lower_transfer hflatE hszE heqE hltE hirr hW hq hp0 hp
  subst hflatD hszD
  have hanti := anti_of_tieClasses heqD hltD
  have hstrict := strict_of_tieClasses hltD
  have hX := irreducible_cl realTemperedStandardIrreducible heqD
  have hθ := RealReverseInduced.theta_eq_zero_of_mem realLeviChartIntegrable
    realLeviParabolicIntegration hanti hstrict hX W hW.1 hW.2 hWtop hw u
  obtain ⟨K, -, hlim⟩ := tendsto_scaled realLeviChartIntegrable realLeviParabolicIntegration
    (realRank_flat dssD) hanti hstrict u.2 (w : StdSpace _ _).2
  rw [hθ, mul_zero] at hlim
  have hev := hlim.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < ε by rw [norm_zero]; exact hε))
  have hexp : scaleExponent (RealLeviSlices.sz dssD) (realPositionBlockExponent es) =
      scaleExponent (RealLeviSlices.sz dssD)
        (fun l => (realPositionExponent (flat dssD) l).re) := by
    rw [scaleExponent_re_flat]
    unfold scaleExponent
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hall p p.2]
  obtain ⟨m, hm1, hm2⟩ := (hlow.and hev).exists
  have hcpos : 0 < ‖scaleChar (RealLeviSlices.sz dssD) (realPositionCharacter (flat dssD))
      (cast_add_one_pos m)‖ :=
    norm_pos_iff.mpr (scaleChar_ne_zero (isSignedPower (flat dssD)) (cast_add_one_pos m))
  rw [norm_mul, norm_inv, inv_mul_lt_iff₀ hcpos,
    norm_scaleChar (isSignedPower (flat dssD)) (cast_add_one_pos m), ← hexp] at hm2
  have := hm1.trans_lt hm2
  rw [mul_comm] at this
  exact lt_irrefl _ this

/-- **Equal totals.** The identity matrix of `𝔤𝔩_N` acts on `X(xs)` by the sum of the position
exponents of `xs` (`realStandardLie_identity`); through `p` and `q` both sums are the scalar by
which it acts on `V ≠ 0`. Their real parts are the sums of the block exponents. -/
theorem sum_blockExponent_eq {n : ℕ} {ds es : List RealBlock} (hds : realRank ds = n)
    (hes : realRank es = n)
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hirr : IsIrreducibleGKModule ρ π)
    {W : Submodule ℂ (StdSpace n ds)}
    (hW : IsGKSubmodule (realStandardRep n ds) (realStandardLie n ds) W)
    {q : W →ₗ[ℂ] V} (hq : IsGKSubquotientMap ρ π hW q)
    {p : StdSpace n es →ₗ[ℂ] V} (hp0 : p ≠ 0) (hp : IsRealStandardIntertwiner n ρ π es p) :
    ∑ l ∈ range n, realPositionBlockExponent es l =
      ∑ l ∈ range n, realPositionBlockExponent ds l := by
  have hps := hp.surjective hirr hp0
  have := hirr.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨x, rfl⟩ := hps v
  obtain ⟨w, hw⟩ := hq.1 (p x)
  have h1 : π ((1 : ℂ) ⊗ₜ[ℝ] (1 : Matrix (Fin n) (Fin n) ℝ)) (p x) =
      realStandardCentralExponent n es • p x := by
    rw [← hp.map_realStandardLie, realStandardLie_identity, map_smul]
  have h2 : π ((1 : ℂ) ⊗ₜ[ℝ] (1 : Matrix (Fin n) (Fin n) ℝ)) (p x) =
      realStandardCentralExponent n ds • p x := by
    rw [← hw, ← hq.2.2]
    have e : (⟨realStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] (1 : Matrix (Fin n) (Fin n) ℝ)) w,
        hW.2 _ w w.2⟩ : W) = realStandardCentralExponent n ds • w :=
      Subtype.ext (realStandardLie_identity n ds w)
    rw [e, map_smul]
  have hc : realStandardCentralExponent n es = realStandardCentralExponent n ds := by
    have h3 : (realStandardCentralExponent n es - realStandardCentralExponent n ds) • p x = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hv
  have hre : ∀ xs : List RealBlock, realRank xs = n →
      (realStandardCentralExponent n xs).re = ∑ l ∈ range n, realPositionBlockExponent xs l := by
    intro xs hxs
    rw [realStandardCentralExponent, Complex.re_sum,
      Fin.sum_univ_eq_sum_range (fun l => (realPositionExponent xs l).re)]
    have h := sum_expDev_eq_zero xs
    rw [hxs] at h
    simp only [expDev, Finset.sum_sub_distrib] at h
    linarith
  rw [← hre es hes, ← hre ds hds, hc]

/-! ## Arbitrary rank -/

/-- `weighted_le` for a module of rank `n = ∑ sz_i`. -/
theorem weighted_le_of_eq {n c : ℕ} {sz : Fin c → ℕ} (hn : ∑ i, sz i = n)
    {ds es : List RealBlock}
    {dss : Fin c → List RealBlock} (hflat : flat dss = es) (hsz : RealLeviSlices.sz dss = sz)
    (heq : ∀ i, ∀ x ∈ dss i, ∀ y ∈ dss i, realBlockExponent x = realBlockExponent y)
    (hlt : ∀ i j : Fin c, i < j → ∀ x ∈ dss i, ∀ y ∈ dss j,
      realBlockExponent y < realBlockExponent x)
    (hds : realRank ds = n)
    (hanti : ∀ p q : ℕ, p ≤ q → q < n →
      realPositionBlockExponent ds q ≤ realPositionBlockExponent ds p)
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hirr : IsIrreducibleGKModule ρ π)
    {W : Submodule ℂ (StdSpace n ds)}
    (hW : IsGKSubmodule (realStandardRep n ds) (realStandardLie n ds) W)
    {q : W →ₗ[ℂ] V} (hq : IsGKSubquotientMap ρ π hW q)
    {p : StdSpace n es →ₗ[ℂ] V} (hp0 : p ≠ 0) (hp : IsRealStandardIntertwiner n ρ π es p) :
    ∑ p : Fin (∑ i, sz i), ((cls sz p : ℕ) : ℝ) *
      (realPositionBlockExponent ds p - realPositionBlockExponent es p) ≤ 0 := by
  subst hn
  exact weighted_le hflat hsz heq hlt hds (fun p q hpq => hanti p q hpq q.2) hirr hW hq hp0 hp

/-- `not_forall_eq` for a module of rank `n = ∑ sz_i`. -/
theorem not_forall_eq_of_eq {n c : ℕ} {sz : Fin c → ℕ} (hn : ∑ i, sz i = n)
    {ds es : List RealBlock} {dssD dssE : Fin c → List RealBlock}
    (hflatD : flat dssD = ds) (hszD : RealLeviSlices.sz dssD = sz)
    (heqD : ∀ i, ∀ x ∈ dssD i, ∀ y ∈ dssD i, realBlockExponent x = realBlockExponent y)
    (hltD : ∀ i j : Fin c, i < j → ∀ x ∈ dssD i, ∀ y ∈ dssD j,
      realBlockExponent y < realBlockExponent x)
    (hflatE : flat dssE = es) (hszE : RealLeviSlices.sz dssE = sz)
    (heqE : ∀ i, ∀ x ∈ dssE i, ∀ y ∈ dssE i, realBlockExponent x = realBlockExponent y)
    (hltE : ∀ i j : Fin c, i < j → ∀ x ∈ dssE i, ∀ y ∈ dssE j,
      realBlockExponent y < realBlockExponent x)
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hirr : IsIrreducibleGKModule ρ π)
    {W : Submodule ℂ (StdSpace n ds)}
    (hW : IsGKSubmodule (realStandardRep n ds) (realStandardLie n ds) W) (hWtop : W ≠ ⊤)
    {q : W →ₗ[ℂ] V} (hq : IsGKSubquotientMap ρ π hW q)
    {p : StdSpace n es →ₗ[ℂ] V} (hp0 : p ≠ 0) (hp : IsRealStandardIntertwiner n ρ π es p) :
    ¬ ∀ l < n, realPositionBlockExponent es l = realPositionBlockExponent ds l := by
  subst hn
  exact not_forall_eq hflatD hszD heqD hltD hflatE hszE heqE hltE hirr hW hWtop hq hp0 hp

end Core

end RealLanglandsDominance

end Langlands.Archimedean
