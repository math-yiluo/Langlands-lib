import Langlands.Representation.NormalizedIntertwining.SpehBlockSplitAssembly
import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidueInputs
import Langlands.Representation.NormalizedIntertwining.DiscretePairNormalizationCancellation
import Langlands.Representation.NormalizedIntertwining.DiscretePairPrescribedDenominator
import Langlands.Representation.NormalizedIntertwining.DiscretePairSpehGapsLPolynomial
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof
import Langlands.Representation.Classification.TadicLengthOneParameters
import Langlands.Representation.Classification.SegmentHeadContragredient

/-!
# Off-pole holomorphy for a Speh block and a square-integrable block

The proof uses the cut denominator for a square-integrable pair and
the three-block descent of MW §I.6.2 (i).
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear HarmonicAnalysis Classification Shahidi
  PadicField.TopologicalData

universe uF uV

section SpehZero

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- A Speh block of length one of an irreducible unitarizable square-integrable `δ` is itself
irreducible, unitarizable and square-integrable. -/
private theorem blockProperties_of_isSpehBlock_zero
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (hn : 0 < n)
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (hδ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((0 + 1) * n) F.Carrier)}
    (hV : IsSpehBlock F ψ ν hn δ 0 V) :
    letI := F.canonicalTopologicalData.topology
    Representation.IsIrreducible V.representation ∧ IsUnitarizable V.representation ∧
      F.canonicalTopologicalData.IsSquareIntegrable V.representation :=
  blockProperties_lengthOneSpeh F F.canonicalTopologicalData (spehBlockDatum hn δ 0) V
    (isSpeh_of_isSpehBlock ψ ν hn hδ hV) rfl

/-- The segment-head relation passes along an isomorphism `h ▸ V ≅ δ` of representations of
groups of equal rank. -/
private theorem isSegmentHead_cast_of_iso {m n : ℕ} (h : m = n)
    (Δ : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
    (hΔ₁ : Δ.degree = m)
    (V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier))
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (e : letI := F.canonicalTopologicalData.topology; (h ▸ V) ≅ δ)
    (hhead : F.canonicalTopologicalData.IsSegmentHead Δ (hΔ.symm ▸ δ)) :
    F.canonicalTopologicalData.IsSegmentHead Δ (hΔ₁.symm ▸ V) := by
  let := F.canonicalTopologicalData.topology
  subst h
  subst hΔ
  exact hhead.of_equiv (SmoothRep.equivOfIso e.symm)

/-- A Speh block of length one of `δ` is the head of every segment of which `δ` is the head. -/
private theorem isSegmentHead_of_isSpehBlock_zero
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (hn : 0 < n)
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (hδ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((0 + 1) * n) F.Carrier)}
    (hV : IsSpehBlock F ψ ν hn δ 0 V)
    (Δ : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
    (hhead : F.canonicalTopologicalData.IsSegmentHead Δ (hΔ.symm ▸ δ))
    (hΔ₁ : Δ.degree = (0 + 1) * n) :
    F.canonicalTopologicalData.IsSegmentHead Δ (hΔ₁.symm ▸ V) := by
  have hS := isSpeh_of_isSpehBlock ψ ν hn hδ hV
  have h : (spehBlockDatum hn δ 0).degree = (spehBlockDatum hn δ 0).rank := by
    change (0 + 1) * n = n
    rw [zero_add, one_mul]
  obtain ⟨e⟩ := (spehLengthOneComparison F F.canonicalTopologicalData (spehBlockDatum hn δ 0) h V
    rfl hS.1).mp hS
  exact isSegmentHead_cast_of_iso.{uF, uV} h Δ hΔ hΔ₁ V δ e hhead

end SpehZero

section Point

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- The point condition `IsSpehDiscretePairPoint` moves with the length: if `w` has the
imaginary part of `w₀ - w₁` and the real part of `w₁` of `s`, and
`Re w₀ + k'/2 = Re s₀ + k/2`, then the condition for `(k, s)` gives it for `(k', w)`. -/
private theorem IsSpehDiscretePairPoint.shift
    {Δ Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF}}
    {ρ : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank)}
    {ρ' : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank)}
    {k k' : ℕ} {s w : Fin 2 → ℂ} (hs : IsSpehDiscretePairPoint.{uF, uV} F Δ Δ' ρ ρ' k s)
    (him : (w 0 - w 1).im = (s 0 - s 1).im)
    (hre : (w 0).re + (k' : ℝ) / 2 = (s 0).re + (k : ℝ) / 2) (h1 : (w 1).re = (s 1).re) :
    IsSpehDiscretePairPoint.{uF, uV} F Δ Δ' ρ ρ' k' w := by
  obtain ⟨h₁, h₂⟩ := hs
  refine ⟨?_, ?_⟩
  · simp only [him]
    exact h₁
  · linarith

end Point

private theorem min_eq_sum_sub_abs (l l' : ℕ) :
    ((min l l' : ℕ) : ℝ) = 1 + ((l : ℝ) - 1) / 2 + ((l' : ℝ) - 1) / 2 -
      |((l : ℝ) - 1) / 2 - ((l' : ℝ) - 1) / 2| := by
  obtain h | h := le_total l l'
  · have h' : (l : ℝ) ≤ l' := by exact_mod_cast h
    rw [min_eq_left h, abs_of_nonpos (by linarith)]
    ring
  · have h' : (l' : ℝ) ≤ l := by exact_mod_cast h
    rw [min_eq_right h, abs_of_nonneg (by linarith)]
    ring

/-- The two square-integrable gaps needed for the off-pole Speh reduction. -/
private def DiscretePairSpehGapsHolomorphy : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData (twoBlocks n n' hn hn')),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ IsUnitarizable (π i).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π i).representation) →
    ∀ (Δ : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
      (ρ : letI := F.canonicalTopologicalData.topology
        SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank)),
      (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ →
      (letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ.obj.representation) →
      F.canonicalTopologicalData.IsSegmentHead Δ (hΔ.symm ▸ π 0) →
    ∀ (Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ' : Δ'.degree = n')
      (ρ' : letI := F.canonicalTopologicalData.topology
        SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank)),
      (Δ'.twist (((Δ'.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ' →
      (letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ'.obj.representation) →
      F.canonicalTopologicalData.IsSegmentHead Δ' (hΔ'.symm ▸ π 1) →
    ∀ s : Fin 2 → ℂ,
      let T := F.canonicalTopologicalData
      let y : ℝ := (s 0 - s 1).im
      let t : ℝ := ((Δ.length : ℝ) - 1) / 2
      let t' : ℝ := ((Δ'.length : ℝ) - 1) / 2
      (∃ h : Δ'.rank = Δ.rank, letI := T.topology
        Nonempty (SmoothRep.twist (T.determinantComplexPower Δ.rank (Complex.I * (y : ℂ)))
          (T.isOpen_ker_determinantComplexPower Δ.rank (Complex.I * (y : ℂ))) ρ.obj ≅ h ▸ ρ'.obj)) →
      ((s 0 - s 1).re = -|t - t'| ∨ (s 0 - s 1).re < -(1 + t + t')) →
      IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) π s

/-- Splitting off the lowest exponent gives the required off-pole holomorphy
from the two square-integrable ranges. -/
private theorem spehDiscretePairOffPoleHolomorphy_of_discretePairGaps
    (hDP : DiscretePairSpehGapsHolomorphy.{uF, uV}) :
    SpehDiscretePairOffPoleHolomorphyStatement.{uF, uV} := by
  intro p _ F ψ ν n n' hn hn' δ δ' hδ hδ' Δ hΔ ρ hρ hρu hhead Δ' hΔ' ρ' hρ' hρ'u hhead' k J
    hJ0 hJ1 hbelow s hs hkoff
  let := F.canonicalTopologicalData.topology
  have hc : 0 < (0 + 1) * n' := Nat.mul_pos (Nat.succ_pos 0) hn'
  have hΔ'₁ : Δ'.degree = (0 + 1) * n' := by rw [hΔ', zero_add, one_mul]
  have hJ1p := blockProperties_of_isSpehBlock_zero.{uF, uV} ψ ν hn' hδ' hJ1
  have hhead₁' := isSegmentHead_of_isSpehBlock_zero.{uF, uV} ψ ν hn' hδ' hJ1 Δ' hΔ' hhead' hΔ'₁
  cases k with
  | zero =>
    have hΔ₀ : Δ.degree = (0 + 1) * n := by rw [hΔ, zero_add, one_mul]
    have hJ0p := blockProperties_of_isSpehBlock_zero.{uF, uV} ψ ν hn hδ hJ0
    have hhead₀ := isSegmentHead_of_isSpehBlock_zero.{uF, uV} ψ ν hn hδ hJ0 Δ hΔ hhead hΔ₀
    have hz : 0 < (0 + 1) * n := Nat.mul_pos (Nat.succ_pos 0) hn
    have hgap : (s 0 - s 1).re =
        -|((Δ.length : ℝ) - 1) / 2 - ((Δ'.length : ℝ) - 1) / 2| := by
      rw [Complex.sub_re]
      have hpoint := hs.2
      push_cast at hpoint
      linarith
    exact hDP p F ψ ν _ _ hz hc J
      (by intro i; fin_cases i; exacts [hJ0p, hJ1p]) Δ hΔ₀ ρ hρ hρu hhead₀ Δ' hΔ'₁ ρ' hρ' hρ'u
      hhead₁' s hs.1 (Or.inl hgap)
  | succ k' =>
    have hk : min Δ.length Δ'.length < k' + 1 := by omega
    obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by omega⟩
    have ha : 0 < (0 + 1) * (n₀ + 1) := Nat.mul_pos (Nat.succ_pos 0) n₀.succ_pos
    have hb : 0 < (k' + 1) * (n₀ + 1) := Nat.mul_pos k'.succ_pos n₀.succ_pos
    have h0 : (k' + 1 + 1) * (n₀ + 1) = (0 + 1) * (n₀ + 1) + (k' + 1) * (n₀ + 1) := by ring
    have h0W : (0 + k' + 1 + 1) * (n₀ + 1) = (0 + 1) * (n₀ + 1) + (k' + 1) * (n₀ + 1) := by
      ring
    have hW0 : (k' + 1 + 1) * (n₀ + 1) = (0 + k' + 1 + 1) * (n₀ + 1) := by ring
    have hN : (k' + 1 + 1) * (n₀ + 1) + (0 + 1) * n' =
        (0 + 1) * (n₀ + 1) + (k' + 1) * (n₀ + 1) + (0 + 1) * n' := by
      rw [h0]
    obtain ⟨V', hV'⟩ := exists_heq_smoothRep h0 (J 0)
    obtain ⟨W, hW⟩ := exists_heq_smoothRep hW0 (J 0)
    have hWs : IsSpehBlock F ψ ν hn δ (0 + k' + 1) W :=
      isSpehBlock_of_heq F ψ ν (by rw [zero_add]) hW hJ0
    have hWV' : HEq W V' := hW.symm.trans hV'
    obtain ⟨ρs, hρ0, hρ1, f, hf⟩ :=
      exists_spehBlock_split_embedding ψ ν n₀ 0 k' δ hδ W hWs V' hWV'
    have hB := twoBlocks_heq (Nat.mul_pos (k' + 1).succ_pos hn) hc
      (Nat.add_pos_left ha ((k' + 1) * (n₀ + 1))) hc h0 rfl
    have hπJ : HEq J (pairBlocks (Nat.add_pos_left ha ((k' + 1) * (n₀ + 1))) hc V' (J 1)) :=
      (heq_of_eq (eq_pairBlocks _ _ J)).trans
        (pairBlocks_heq _ _ _ _ h0 rfl hV' HEq.rfl)
    have hS := isSpeh_of_isSpehBlock ψ ν hn hδ hWs
    have hS₁ := isSpeh_of_isSpehBlock ψ ν hn hδ hρ0
    have hS₂ := isSpeh_of_isSpehBlock ψ ν hn hδ hρ1
    have hR := isSpeh_of_isSpehBlock ψ ν hn' hδ' hJ1
    have hfac := (isPairFactorSplitting_spehLeft ψ ν hn hn' hS hS₁ hS₂ hR).congr_left h0W hWV'
    have hJ0i := isIrreducible_isAdmissible_of_isSpehBlock ψ ν hn hδ hJ0
    have hJ1i := isIrreducible_isAdmissible_of_isSpehBlock ψ ν hn' hδ' hJ1
    have hρ0i := isIrreducible_isAdmissible_of_isSpehBlock ψ ν hn hδ hρ0
    have hρ1i := isIrreducible_isAdmissible_of_isSpehBlock ψ ν hn hδ hρ1
    have hV'i := isIrreducible_isAdmissible_of_heq h0 hV' hJ0i
    have hΔ₁ : Δ.degree = (0 + 1) * (n₀ + 1) := by rw [hΔ, zero_add, one_mul]
    have hρ0p := blockProperties_of_isSpehBlock_zero.{uF, uV} ψ ν hn hδ hρ0
    have hhead₀ := isSegmentHead_of_isSpehBlock_zero.{uF, uV} ψ ν hn hδ hρ0 Δ hΔ hhead hΔ₁
    let w₁ : Fin 2 → ℂ := ![s 0 + spehSplitShift 0 k' 0, s 1]
    have him : (w₁ 0 - w₁ 1).im = (s 0 - s 1).im := by
      simp [w₁, spehSplitShift]
    have hre : (w₁ 0 - w₁ 1).re <
        -(1 + ((Δ.length : ℝ) - 1) / 2 + ((Δ'.length : ℝ) - 1) / 2) := by
      have hk' : ((min Δ.length Δ'.length : ℕ) : ℝ) < (k' : ℝ) + 1 := by exact_mod_cast hk
      have hmin := min_eq_sum_sub_abs Δ.length Δ'.length
      have hpoint := hs.2
      simp only [w₁, spehSplitShift, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sub_re,
        Complex.add_re, Complex.ofReal_re]
      push_cast at hpoint
      linarith
    have h₁ := hDP p F ψ ν _ _ ha hc
      (pairBlocks ha hc (ρs 0) (J 1)) (by intro i; fin_cases i; exacts [hρ0p, hJ1p])
      Δ hΔ₁ ρ hρ hρu hhead₀ Δ' hΔ'₁ ρ' hρ' hρ'u hhead₁' w₁
      (by simpa only [him] using hs.1) (Or.inr hre)
    have hpt : IsSpehDiscretePairPoint.{uF, uV} F Δ Δ' ρ ρ' k'
        ![s 0 + spehSplitShift 0 k' 1, s 1] := by
      refine IsSpehDiscretePairPoint.shift hs ?_ ?_ ?_
      · simp [spehSplitShift]
      · simp only [spehSplitShift, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
          Complex.ofReal_re]
        push_cast
        ring
      · rfl
    have h₂ := hbelow k' (Nat.lt_succ_self k') (pairBlocks hb hc (ρs 1) (J 1)) hρ1 hJ1 _ hpt
    have hcore := isNormalizedHolomorphicAt_of_firstBlockEmbedding.{uF, uV}
      ((0 + 1) * (n₀ + 1)) ((k' + 1) * (n₀ + 1)) ((0 + 1) * n') ha hb hc
      (pairBlocks (Nat.add_pos_left ha ((k' + 1) * (n₀ + 1))) hc V' (J 1))
      (by intro i; fin_cases i; exacts [hV'i, hJ1i]) ρs
      (by intro i; fin_cases i; exacts [hρ0i, hρ1i]) (spehSplitShift 0 k') f hf hfac
      (pairBlocks ha hc (ρs 0) (J 1)) rfl rfl (pairBlocks hb hc (ρs 1) (J 1)) rfl rfl s
      h₁ h₂
    exact (isNormalizedHolomorphicAt_congr hN hB hπJ (by exact HEq.rfl)
      (by exact HEq.rfl)).mpr hcore

section RankOne

open _root_.Polynomial RankinSelberg MeasureTheory

private theorem linearCutFactor_dvd_of_eval_zero {x : ℂ} (hx : x ≠ 0)
    {L : ℂ[X]} (hL : L.eval x = 0) : (1 - C x⁻¹ * X) ∣ L := by
  have hfac : (1 - C x⁻¹ * X : ℂ[X]) = C (-x⁻¹) * (X - C x) := by
    rw [mul_sub, ← C_mul, neg_mul, inv_mul_cancel₀ hx]
    simp only [map_neg, map_one]
    ring
  obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot.mpr hL : X - C x ∣ L)
  refine ⟨C (-x) * Q, ?_⟩
  rw [hQ, hfac]
  calc
    (X - C x) * Q = (C (-x⁻¹) * C (-x)) * ((X - C x) * Q) := by
      rw [← C_mul, neg_mul_neg, inv_mul_cancel₀ hx, map_one, one_mul]
    _ = _ := by ring

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The two relevant gaps for square-integrable blocks have regular
normalized transposition operators. -/
private theorem discretePairSpehGapsHolomorphy : DiscretePairSpehGapsHolomorphy.{uF, uV} := by
  intro p _ F ψ ν n n' hn hn' π hπ Δ hΔ ρ hρ hu hhead Δ' hΔ' ρ' hρ' hu' hhead' s
  dsimp only
  intro hmatch hgap
  obtain ⟨n', rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
  let T := F.canonicalTopologicalData
  let := T.topology
  let : MeasurableSpace F.Carrier := borel _
  let : BorelSpace F.Carrier := ⟨rfl⟩
  have : ν.val.measure.IsAddHaarMeasure := ν.val.isAddHaar
  let B := Shahidi.twoBlocks n (n' + 1) hn hn'
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hσ : (Fin.revPerm : Equiv.Perm (Fin 2)) = σ := by
    ext i
    fin_cases i <;> decide
  let d : ∀ i : Fin 2, SquareIntegrableSegmentParameter.{uF, uV} F T (B.size i) (π i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨Δ, hΔ, ρ, hρ, hu, hhead⟩
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact ⟨Δ', hΔ', ρ', hρ', hu', hhead'⟩
  have hπsi (i : Fin 2) :
      (π i).IsIrreducible ∧ T.IsSquareIntegrable (π i).representation :=
    ⟨(hπ i).1, (hπ i).2.2⟩
  have hπa (i : Fin 2) :
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible :=
    ⟨(hπ i).1, (Unramified.isTempered_of_isSquareIntegrable F T (hπ i).2.2).isAdmissible⟩
  obtain ⟨L, e, hL⟩ := inversionPairFactorsExistence.{uF, uV} p F ψ ν
    (n + (n' + 1)) B π hπa σ
  have hinv : (0, 1) ∈ permutationInversions 2 σ := by
    rw [show permutationInversions 2 σ = {(0, 1)} from permutationInversions_swap_adjacent rfl]
    exact Finset.mem_singleton_self _
  have h01 := (hL (0, 1) hinv).1
  have hphase (k : Fin (min Δ.length Δ'.length)) : ‖segmentPairCutPhase Δ Δ' k‖ = 1 := by
    rw [segmentPairCutPhase, norm_pow, norm_div,
      centeredSegmentUniformizerScalar_norm_eq_one Δ ρ hρ hu,
      centeredSegmentUniformizerScalar_norm_eq_one Δ' ρ' hρ' hu', div_one, one_pow]
  let D := segmentPairCentralPolynomial Δ Δ'
  obtain ⟨U, a, hU, ha, hden⟩ :
      ∃ (U : RationalFamily («T» := T) (B := B) (B' := permutedShape B σ) («ι» := Fin 2)
        π (permutedBlocks (B := B) σ π) id (permutedParameter (B := B) σ))
        (a : RegularFunction T (Fin 2)),
        IsSelfDualUnnormalizedPresentation.{uF, uV} F ψ ν (B := B) σ π U ∧
        (∀ w, regularEval T a w ≠ 0) ∧
        (∀ w, U.denAt w = regularEval T a w *
          D.eval (spectralPoint T.residueCardinality (w 0 - w 1))) := by
    rw [← hσ]
    exact Unnormalized.exists_discretePairPresentation.{uF, uV} F B ν.val.measure rfl π hπa
      (fun i => (d i).segment) (fun i => (d i).degree_eq) (fun i => (d i).head)
      (Classical.choose hmatch) hphase
  let z := s 0 - s 1
  let x := spectralPoint T.residueCardinality z
  let t := ((Δ.length : ℝ) - 1) / 2
  let t' := ((Δ'.length : ℝ) - 1) / 2
  change z.re = -|t - t'| ∨ z.re < -(1 + t + t') at hgap
  have hshift := discretePairLPolynomial_eval_ne_zero_outside ψ ν π d hπsi 0 1 h01
    (1 + s 0 - s 1) (by
      change (1 + s 0 - s 1).re < -(t + t') ∨ -|t - t'| < (1 + s 0 - s 1).re
      have hre : (1 + s 0 - s 1).re = 1 + z.re := by
        simp only [z, Complex.sub_re, Complex.add_re, Complex.one_re]
        ring
      rw [hre]
      rcases hgap with h | h
      · right
        linarith only [h]
      · left
        linarith only [h])
  have hcommon : ∃ H D' L' : ℂ[X], D = H * D' ∧ L 0 1 = H * L' ∧ D'.eval x ≠ 0 := by
    by_cases hD : D.eval x = 0
    · obtain ⟨k, D', hk, hD', hfac⟩ := segmentPairCentralPolynomial_simple Δ Δ' hphase z hD
      change z.re = (k.val : ℝ) - (t + t') at hk
      have hz : z.re = -|t - t'| := hgap.resolve_right (by
        intro hlt
        have hk₀ : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
        linarith only [hk, hlt, hk₀])
      have hzero : (L 0 1).eval x = 0 :=
        discretePairLPolynomial_eval_zero_at_lastShift ψ ν π d hπsi 0 1 h01 z hz hmatch
      have hx : x ≠ 0 := (spectralShiftUnit T.residueCardinality T.residueCardinality_gt_one z).ne_zero
      obtain ⟨L', hL'⟩ := linearCutFactor_dvd_of_eval_zero hx hzero
      exact ⟨1 - C x⁻¹ * X, D', L', hfac, hL', hD'⟩
    · exact ⟨1, D, L 0 1, (one_mul D).symm, (one_mul (L 0 1)).symm, hD⟩
  obtain ⟨H, D', L', hD, hLfac, hD'⟩ := hcommon
  exact normalizedSwap_regular_of_commonFactor ψ ν π L e s a D H D' L' U hU hL hden
    hD hLfac (ha s) hD' hshift

end RankOne

/-- In the off-pole cases of MW §I.6.2 (i), the normalized transposition of a
Speh block with a square-integrable block is regular at the specified point. -/
theorem spehDiscretePairOffPoleHolomorphy : SpehDiscretePairOffPoleHolomorphyStatement.{uF, uV} :=
  spehDiscretePairOffPoleHolomorphy_of_discretePairGaps discretePairSpehGapsHolomorphy

end Langlands.NormalizedIntertwining
