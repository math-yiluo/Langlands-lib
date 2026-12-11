import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidueInputs
import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidueTarget

/-!
# Proof of MW I.6.2 (5): no maps from `J(δ, -a-1, 0) × δ''` to `d × d' × J(δ, -a, 0)`

Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.6.2, proof of (i), assertion (5),
printed pp. 620–621. Through the inverse-transpose pullback, the source is left reduced for
the dual `A'` of the beginning of the union segment `ν^c Δu` (module `SpehBlockRightEnds`),
while the target embeds into `A' × σ` (module `SpehDiscretePairResidueTarget`). So every
intertwining map vanishes (module `LeftReducedHomVanishing`). See the paired Markdown.
-/

noncomputable section

set_option linter.style.haveILetI false

open CategoryTheory

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis PadicField.TopologicalData Classification
open MoeglinWaldspurger.Derivation Classification.LeftCuspidalDerivative
open Classification.ProductCommutation Classification.CuspidalProductContragredient
open SpehBlockRightEnds SpehDiscretePairResidueTarget

universe uF uV

section Transport

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

theorem leftReduced_of_castIso {d r s : ℕ}
    {A : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := d)}
    {X : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r F.Carrier)}
    {Y : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear s F.Carrier)}
    (h : CastIso T X Y) (hX : LeftReduced F T A X) : LeftReduced F T A Y := by
  obtain ⟨rfl, ⟨e⟩⟩ := h
  exact leftReduced_of_iso e hX

theorem hasFiniteLength_of_castIso {r s : ℕ}
    {X : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r F.Carrier)}
    {Y : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear s F.Carrier)}
    (h : CastIso T X Y) (hX : letI := T.topology; X.HasFiniteLength) :
    letI := T.topology; Y.HasFiniteLength := by
  let := T.topology
  obtain ⟨rfl, ⟨e⟩⟩ := h
  exact Derivative.ProductDerivativesFiniteLength.hasFiniteLength_of_iso e hX

end Transport

/-- **MW I.6.2 (5).** Every intertwining map `I((J, J'), s) → I(K, u)` vanishes for the
target `d × d' × J(δ, -a, 0)` of `IsSpehDiscretePairResidueImage`. -/
theorem spehDiscretePairResidueHomVanishing :
    SpehDiscretePairResidueHomVanishingStatement.{uF, uV} := by
  intro p _ F ψ ν n n' hn hn' δ δ' hδ hδ' Δ hΔ ρ hρ hρu hhead Δ' hΔ' ρ' hρ' hρ'u hhead' k J hJ0
    hJ1 s hpt a hk hmin B K u hY g
  subst hk
  let := F.canonicalTopologicalData.topology
  -- the cuspidal datum `κ`: the beginning of `ν^c Δu`, `c = s₀ + (a + 1)/2`
  set t : ℝ := ((Δ.length : ℝ) - 1) / 2 with ht
  set c0 := (Δ.twist t).base with hc0
  set w : ℂ := s 0 - ((a : ℂ) + 1) / 2 - (t : ℂ) with hw
  set c : ℂ := s 0 + ((a : ℂ) + 1) / 2 with hc
  let Δu : F.canonicalTopologicalData.Segment.{max uF uV, uF} :=
    { base := Δ.base.twist (-((a : ℝ) + 1))
      length := max Δ.length Δ'.length + (a + 1)
      length_pos := Nat.add_pos_right _ a.succ_pos }
  have hlen : Δ.length + a < Δu.length := by
    have := le_max_left Δ.length Δ'.length
    change Δ.length + a < max Δ.length Δ'.length + (a + 1)
    omega
  have hκ : (complexTwistSegment F.canonicalTopologicalData c Δu).base =
      cuspidalComplexTwist F.canonicalTopologicalData w c0 := by
    have hwκ : cuspidalComplexTwist F.canonicalTopologicalData w c0 =
        (cuspidalComplexTwist F.canonicalTopologicalData c c0).twist (-((a : ℝ) + 1) + -t) :=
      cuspidalComplexTwist_eq_twist F.canonicalTopologicalData c0 (by rw [hw, hc]; push_cast; ring)
    change cuspidalComplexTwist _ c (Δ.base.twist _) = _
    rw [hwκ, base_eq_twist_neg F.canonicalTopologicalData Δ t, CuspidalDatum.twist_twist,
      cuspidalComplexTwist_twist]
  -- a representative of the beginning of `ν^c Δu` and its smooth dual
  let AΓ := Quotient.out (complexTwistSegment F.canonicalTopologicalData c Δu).base.cls
  have hAΓ : (complexTwistSegment F.canonicalTopologicalData c Δu).base.IsRepresentedBy AΓ :=
    Quotient.out_eq _
  let A' := dualRep F.canonicalTopologicalData AΓ
  have hA' : (dualDatum (complexTwistSegment F.canonicalTopologicalData c Δu).base).IsRepresentedBy
      A' := dualRep_represents hAΓ
  -- the source
  have hw0 : w.re < (s 0).re - ((Δ.length : ℝ) - 1) / 2 + ((a + 1 : ℕ) : ℝ) / 2 := by
    simp only [hw, ht, Complex.sub_re, Complex.div_re, Complex.add_re, Complex.natCast_re,
      Complex.one_re, Complex.ofReal_re]
    norm_num
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have hw1 : w.re < (s 1).re - ((Δ'.length : ℝ) - 1) / 2 + ((0 : ℕ) : ℝ) / 2 := by
    obtain ⟨-, hre⟩ := hpt
    have habs := neg_le_abs (((Δ.length : ℝ) - 1) / 2 - ((Δ'.length : ℝ) - 1) / 2)
    simp only [hw, ht, Complex.sub_re, Complex.div_re, Complex.add_re, Complex.natCast_re,
      Complex.one_re, Complex.ofReal_re] at hre ⊢
    norm_num at hre ⊢
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have hd : 0 < Δ.rank := Δ.rank_pos
  obtain ⟨hred0, hfin0⟩ := IsSpehBlock.itPullback_twist_leftReduced hδ hJ0 Δ hΔ ρ hρ hρu hhead
    (s 0) c0 ρ hρ hρu w hw0 hd A' _ hκ rfl hA'
  obtain ⟨hred1, hfin1⟩ := IsSpehBlock.itPullback_twist_leftReduced hδ' hJ1 Δ' hΔ' ρ' hρ' hρ'u
    hhead' (s 1) c0 ρ hρ hρu w hw1 hd A' _ hκ rfl hA'
  obtain ⟨-, hprod, -, -, -⟩ := leftCuspidalDerivativeLemma.{uF, uV} p F F.canonicalTopologicalData
    Δ.rank A'
  have hX1 := castIso_product_two F.canonicalTopologicalData _ rfl
    (twistedBlocks F.canonicalTopologicalData _ J s)
  have hX2 := (LeftReducedHomVanishing.CastIso.itPullback hX1).trans
    (LeftReducedHomVanishing.castIso_itPullback_binary F.canonicalTopologicalData
      (Nat.mul_pos (a + 1).succ_pos hn) (Nat.mul_pos (0 : ℕ).succ_pos hn') _ _)
  have hXred : LeftReduced F F.canonicalTopologicalData A'
      (hermitianItPullback F F.canonicalTopologicalData
        (induced F.canonicalTopologicalData _ J s)) :=
    leftReduced_of_castIso hX2.symm (hprod _ _ _ _ hfin1 hfin0 hred1 hred0)
  have hXfin : (hermitianItPullback F F.canonicalTopologicalData
      (induced F.canonicalTopologicalData _ J s)).HasFiniteLength :=
    hasFiniteLength_of_castIso hX2.symm
      (Derivative.ProductDerivativesFiniteLength.binaryProduct_hasFiniteLength _ _ hfin1 hfin0)
  have hfinish : ∀ (W : ℕ) (σ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear W F.Carrier)),
      Embeds F.canonicalTopologicalData
        (hermitianItPullback F F.canonicalTopologicalData (induced F.canonicalTopologicalData B K u))
        ((F.canonicalTopologicalData.binaryNormalizedProductFunctor
          (complexTwistSegment F.canonicalTopologicalData c Δu).rank W).obj (A'.obj, σ)) →
      g = 0 := fun W σ hE =>
    LeftReducedHomVanishing.eq_zero_of_leftReduced_itPullback F.canonicalTopologicalData A' hXfin
      hXred σ hE g
  rcases hY with ⟨-, hB, ⟨h0, hK0⟩, ⟨h1, hK1⟩, hu0, hu1⟩ |
    ⟨-, hB, ⟨h0, hK0⟩, ⟨h1, hK1⟩, ⟨h2, hK2⟩, hu0, hu1, hu2⟩
  · have hZ := isSegmentHead_complexTwistSegment F.canonicalTopologicalData Δu _ hK0 c
    have hpair := hasLeftEnd_itPullback_pair hK1 Δ hΔ hhead Δu rfl hlen c _ hZ AΓ hAΓ
    have hV0 : CastIso F.canonicalTopologicalData
        (twistedBlocks F.canonicalTopologicalData B K u (B.headIndex hB)) _ :=
      castIso_twist_cast' F.canonicalTopologicalData h0 (K ⟨0, by omega⟩) _ c hu0
    have hV1 : CastIso F.canonicalTopologicalData
        (twistedBlocks F.canonicalTopologicalData B K u (B.tailIndex hB 0)) _ :=
      castIso_twist_cast' F.canonicalTopologicalData h1 (K ⟨1, by omega⟩) _ (c - (a : ℂ) / 2) hu1
    have hY1 := (castIso_product_two F.canonicalTopologicalData B hB
      (twistedBlocks F.canonicalTopologicalData B K u)).trans (CastIso.binary hV0 hV1)
    obtain ⟨_, σ, -, hE⟩ := hpair.of_embeds (LeftReducedHomVanishing.CastIso.itPullback hY1).embeds
    exact hfinish _ σ hE
  · have hZ := isSegmentHead_complexTwistSegment F.canonicalTopologicalData Δu _ hK1 c
    have hpair := hasLeftEnd_itPullback_pair hK2 Δ hΔ hhead Δu rfl hlen c _ hZ AΓ hAΓ
    have hV1 : CastIso F.canonicalTopologicalData
        (twistedBlocks F.canonicalTopologicalData B K u (B.tailIndex hB 0)) _ :=
      castIso_twist_cast' F.canonicalTopologicalData h1 (K ⟨1, by omega⟩) _ c hu1
    have hV2 : CastIso F.canonicalTopologicalData
        (twistedBlocks F.canonicalTopologicalData B K u (B.tailIndex hB 1)) _ :=
      castIso_twist_cast' F.canonicalTopologicalData h2 (K ⟨2, by omega⟩) _ (c - (a : ℂ) / 2) hu2
    have hY1 := (castIso_product_three F.canonicalTopologicalData B hB
      (twistedBlocks F.canonicalTopologicalData B K u)).trans
        (CastIso.binary (CastIso.refl _) (CastIso.binary hV1 hV2))
    have hY2 := (LeftReducedHomVanishing.CastIso.itPullback hY1).trans
      (LeftReducedHomVanishing.castIso_itPullback_binary F.canonicalTopologicalData
        (B.positive _) (Nat.add_pos_left Δu.degree_pos _) _ _)
    obtain ⟨_, σ, -, hE⟩ := (hpair.binary hd (B.positive _) _).of_embeds hY2.embeds
    exact hfinish _ σ hE

end Langlands.NormalizedIntertwining
