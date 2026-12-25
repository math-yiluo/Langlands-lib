import Langlands.Endoscopy.Weighted.MovingUnit
import Langlands.Endoscopy.Weighted.ParabolicIncidenceProof
import Langlands.Endoscopy.Weighted.UnitIntegrabilityProof
import Langlands.Endoscopy.Weighted.CentralizerHeight
import Langlands.Endoscopy.Weighted.WeightHullProof
import Langlands.Endoscopy.Weighted.LieClassChangeProof
import Langlands.Endoscopy.Weighted.RootWeight

/-! # Two quotient bounds for moving twisted units: the proof

`projectedInvariance` proves `ProjectedInvarianceStatement`: by
`twistedWeight_eq_projectedWeight_of_heightsUnder` and `weightHull` both projected
weights are volumes of projected hulls of the negative full heights, and a common
translation of the full heights translates the projected hull
(`arthurWeight_add_const`).

`movingUnitTerm` proves `MovingUnitTermStatement`. Projected invariance and the
height covariance make every intermediate weight left invariant under the initial
Levi and right invariant under the level. `UnitIncidenceStatement` bounds the
support modulo the initial Levi at each generic shift, and
`shiftedUnitIntegrability` gives eventual integrability. For `MovingOrbit.Outer`
the open level is used: the modified integrand is right invariant under it, by
the weight formula on the support of the test and the height covariance at
`l = 1`, hence locally constant on the quotient. Membership in `unitTerms` then
holds with the given data as witnesses. See the paired Markdown.
-/

noncomputable section
open Filter Topology MeasureTheory Langlands.HarmonicAnalysis Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t m e v y z w s r

/-- Translating the full heights by a common vector translates the projected
hull, so the projected weights agree. -/
theorem projectedInvariance : ProjectedInvarianceStatement.{e} := by
  intro E _ _ _ Φ a hΦ ha L H H' T T' hH hH' hT hT' hu hu' hd
  obtain ⟨d, hd⟩ := hd
  obtain ⟨hLa, hL⟩ := (mem_leviSpaces_iff hΦ ha L.val).1 L.property
  rw [twistedWeight_eq_projectedWeight_of_heightsUnder weightHull hΦ hL hΦ ha hLa hT' hH' hu',
    twistedWeight_eq_projectedWeight_of_heightsUnder weightHull hΦ hL hΦ ha hLa hT hH hu]
  congr 1
  have hfun : (fun S : parabolics Φ a =>
      (relativeSpace Φ L.val).orthogonalProjectionOnto ((↑(-H' S.val) : E))) =
      fun S => (relativeSpace Φ L.val).orthogonalProjectionOnto ((↑(-d) : E)) +
        (relativeSpace Φ L.val).orthogonalProjectionOnto ((↑(-H S.val) : E)) := by
    funext S
    rw [hd S.val S.property, neg_add, Submodule.coe_add, map_add]
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  simp only [projectedWeight]
  rw [hfun]
  exact arthurWeight_add_const _ _ _

/-- A function on `Z \ G` invariant under right translation by an open subgroup is
continuous: its pullback to `G` is constant on the open cosets `gK`. -/
theorem continuous_of_rightTranslate_invariant {G : Type t} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Z : Subgroup G} {β : Type*} [TopologicalSpace β]
    (K : OpenSubgroup G) (φ : LeftQuotient Z → β)
    (hφ : ∀ (k : K) q, φ (rightTranslate Z k.val q) = φ q) : Continuous φ := by
  refine (leftQuotient_isOpenQuotientMap Z).isQuotientMap.continuous_iff.2 ?_
  exact continuous_of_rightInvariant_openSubgroup K _ fun g k hk =>
    hφ ⟨k, hk⟩ (leftQuotientMap Z g)

/-- Convergence at each generic shift through the initial Levi, the modified
integrand through the semisimple centralizer, and the resulting membership in
`unitTerms`. -/
theorem movingUnitTerm : MovingUnitTermStatement.{t,m,e,v,y,z,w,s,r} := by
  intro F _ _ _ _ I _ S G _ _ _ _ _ _ _ _ M _ _ _ _ _ _ _ _ C _ _ _ _ _ _ _ _ Z L H A J
    dg _ dm _ dc _ R OL j ML hL OH q CH W X _ _ B U P D Y _ _ V A₀ _ _ _ π ι p b N a
    hB hV hπ hπc hιl hιr hN hLNK hb hpos hint hd T hT hTsupp hexp
  obtain ⟨d, hd1, hdH⟩ := hd
  -- The projected weights are invariant under the Levi on the left and the level on the right.
  have hinvL : ∀ (J' : leviSpaces D.Φ D.a) (l : L) (g k : G), k ∈ U.K →
      twistedWeight D.Φ J'.val (D.T J' (l.val * g * k)) =
        twistedWeight D.Φ J'.val (D.T J' g) := by
    intro J' l g k hk
    have hl : (j (j.symm l)).val = l.val := by rw [j.apply_symm_apply]
    refine projectedInvariance D.E D.Φ D.a D.roots D.levi J' (D.H g) (D.H (l.val * g * k))
      (D.T J' g) (D.T J' (l.val * g * k)) (D.positive g) (D.positive _) (D.projects g J').1
      (D.projects _ J').1 (D.projects g J').2 (D.projects _ J').2
      ⟨d (j.symm l), fun Q hQ => ?_⟩
    rw [← hl]
    exact hdH (j.symm l) g k hk Q hQ
  -- A compact bound modulo the initial Levi at each generic shift.
  have hev : ∀ᶠ h in 𝓝[positions F S] 1, P.p h = ι (V.left (b h) p) ∧
      ∃ T : Set (LeftQuotient L), IsCompact T ∧
        ∀ g, U.test B (B.conj g (P.p h)) ≠ 0 → leftQuotientMap L g ∈ T := by
    filter_upwards [hpos] with h hh
    obtain ⟨hph, hiso⟩ := hh
    refine ⟨hph, ?_⟩
    rw [hph]
    exact parabolicIncidenceStatement.2.2 B U V ι π L N j.toMulEquiv a (V.left (b h) p) hB hπ
      hπc hιl hιr hN hiso hLNK
  have hIA : ∀ᶠ h in 𝓝[positions F S] 1, D.IntegrableAt h :=
    shiftedUnitIntegrability F I S hL D V ι p b hB hV hιl hιr hb hint hinvL hev
  -- The outer descent through the semisimple centralizer.
  have hOuter : P.Outer S W := by
    refine ⟨⟨U.K, U.isOpen⟩, T, U.isCompact, hT, ?_, hexp⟩
    filter_upwards [hTsupp, D.weight] with h hTh hwh
    have hinv : ∀ (k : (⟨U.K, U.isOpen⟩ : OpenSubgroup G)) qq,
        P.integrand h (rightTranslate Z k.val qq) = P.integrand h qq := by
      intro k qq
      induction qq using Quotient.inductionOn with
      | h g =>
        have hk : k.val ∈ U.K := k.property
        change P.f (B.conj (g * k.val) (P.p h)) * (P.ω (g * k.val) : ℂ) * P.v h (g * k.val) =
          P.f (B.conj g (P.p h)) * (P.ω g : ℂ) * P.v h g
        have hf : P.f (B.conj (g * k.val) (P.p h)) = P.f (B.conj g (P.p h)) := by
          rw [B.conj_mul, D.test]
          exact twistedUnit_test_conj U hk _
        have hω : P.ω (g * k.val) = P.ω g := by
          rw [map_mul, D.unramified k.val hk, mul_one]
        by_cases h0 : P.f (B.conj g (P.p h)) = 0
        · rw [hf, h0, zero_mul, zero_mul, zero_mul, zero_mul]
        · have hv : P.v h (g * k.val) = P.v h g := by
            rw [hwh (g * k.val) (by rwa [hf]), hwh g h0]
            apply twistedWeight_congr
            intro Q hQ
            have hH := hdH 1 g k.val hk Q hQ
            rw [map_one, OneMemClass.coe_one, one_mul, hd1, zero_add] at hH
            simp only [ChamberWeight.modified, hH]
          rw [hf, hω, hv]
    refine ⟨(continuous_of_rightTranslate_invariant _ _ hinv).stronglyMeasurable, ?_, hinv⟩
    intro qq hq
    induction qq using Quotient.inductionOn with
    | h g =>
      change leftQuotientProjection W.sub (leftQuotientMap Z g) ∈ T
      rw [leftQuotientProjection_mk]
      refine hTh g fun h0 => hq ?_
      change P.f (B.conj g (P.p h)) * (P.ω g : ℂ) * P.v h g = 0
      rw [h0, zero_mul, zero_mul]
  refine ⟨hIA, hOuter, fun ι' i k J' hkJ => ?_⟩
  exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, X, B, U, Z, H, dg, inferInstance, R, P, D, i,
    OH, C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, J, dc, inferInstance, CH, q, W, hOuter, hIA, hkJ⟩

/-- Both parts of `MovingUnitStatement`. -/
theorem movingUnitStatement : MovingUnitStatement.{t,m,e,v,y,z,w,s,r} :=
  ⟨projectedInvariance, movingUnitTerm⟩

end Langlands.Endoscopy.Weighted.Unramified
