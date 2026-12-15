import Langlands.Representation.NormalizedIntertwining.ScaledNormalizedHolomorphy
import Langlands.Representation.NormalizedIntertwining.SpehBlockSplitAssembly
import Langlands.Representation.NormalizedIntertwining.DiscretePairPoles
import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairInputs
import Langlands.Representation.Classification.TadicLengthOneParameters
import Langlands.Representation.Classification.SegmentHeadContragredient

/-!
# At most a simple pole for a Speh block and a square-integrable block, from §I.4

MW §I.6.2 (i), printed pp. 619–620: `SpehDiscretePairSimplePoleStatement` follows from
`DiscretePairPoleStatement` (MW §I.4, Lemma (i)), by splitting off the first segment of the Speh
block. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear HarmonicAnalysis Classification Shahidi
  PadicField.TopologicalData

universe uF uV

section Polar

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The regular function `t ↦ 1 - q^(-((t_i - t_j) - z))`, `q` the residue cardinality. -/
def polarRegular (i j : ι) (z : ℂ) : RegularFunction T ι :=
  1 - algebraMap ℂ (RegularFunction T ι)
      (RankinSelberg.spectralPoint T.residueCardinality (-z)) *
    evalRegular T (pairUniformizer T i j)

theorem regularEval_polarRegular (i j : ι) (z : ℂ) (t : ι → ℂ) :
    regularEval T (polarRegular T i j z) t =
      1 - RankinSelberg.spectralPoint T.residueCardinality ((t i - t j) - z) := by
  rw [← regularEvalHom_apply, polarRegular, map_sub, map_one, map_mul, regularEvalHom_apply,
    regularEvalHom_apply, regularEval_algebraMap, regularEval_pairUniformizer,
    ← spectralPoint_add, neg_add_eq_sub]

/-- The factor `t ↦ 1 - q^(-((t_i - t_j) - z))` is entire. -/
theorem analyticOnNhd_polarFactor (i j : ι) (z : ℂ) :
    AnalyticOnNhd ℂ (fun t : ι → ℂ =>
      1 - RankinSelberg.spectralPoint T.residueCardinality ((t i - t j) - z)) Set.univ := by
  have e : (fun t : ι → ℂ =>
      1 - RankinSelberg.spectralPoint T.residueCardinality ((t i - t j) - z)) =
      fun t => regularEval T (polarRegular T i j z) t :=
    funext fun t => (regularEval_polarRegular T i j z t).symm
  rw [e]
  exact analyticOnNhd_regularEval T _

end Polar

section Pair

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

/-- A holomorphic normalized operator stays holomorphic after multiplication by the polar
factor `t ↦ 1 - q^(-((t_i - t_j) - z))`. -/
theorem IsNormalizedHolomorphicAt.isScaledHolomorphicAt_polar {N : ℕ} {B : BlockShape N}
    {σ : Equiv.Perm (Fin B.length)} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {s : Fin B.length → ℂ} (h : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν σ π s)
    (i j : Fin B.length) (z : ℂ) :
    IsScaledHolomorphicAt.{uF, uV} F ψ ν σ π (fun t =>
      1 - RankinSelberg.spectralPoint F.canonicalTopologicalData.residueCardinality
        ((t i - t j) - z)) s :=
  (h.isScaledHolomorphicAt_regular (polarRegular F.canonicalTopologicalData i j z)).congr_fun
    (regularEval_polarRegular F.canonicalTopologicalData i j z)

/-- MW §I.4, Lemma (i), in scaled form: under `DiscretePairPoleStatement`, for two irreducible
unitarizable square-integrable blocks with segments as there, the family
`t ↦ (1 - q^((s_0 - s_1) - (t_0 - t_1))) N((0 1), π, t)` has a presentation regular at every
`s`. If `N((0 1), π, ·)` is holomorphic at `s` this holds for any regular factor; otherwise the
condition `P(s)` of `DiscretePairPoleStatement` holds and the statement supplies it. -/
theorem isScaledHolomorphicAt_of_discretePairPole (hDP : DiscretePairPoleStatement.{uF, uV})
    {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData (twoBlocks n n' hn hn'))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ IsUnitarizable (π i).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π i).representation)
    (Δ : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
    (ρ : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank))
    (hρ : (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ)
    (hρu : letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ.obj.representation)
    (hhead : F.canonicalTopologicalData.IsSegmentHead Δ (hΔ.symm ▸ π 0))
    (Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ' : Δ'.degree = n')
    (ρ' : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank))
    (hρ' : (Δ'.twist (((Δ'.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ')
    (hρ'u : letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ'.obj.representation)
    (hhead' : F.canonicalTopologicalData.IsSegmentHead Δ' (hΔ'.symm ▸ π 1))
    (s : Fin 2 → ℂ) :
    IsScaledHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) π (fun t =>
      1 - RankinSelberg.spectralPoint F.canonicalTopologicalData.residueCardinality
        ((t 0 - t 1) - (s 0 - s 1))) s := by
  obtain ⟨h₁, h₂⟩ :=
    hDP p F ψ ν n n' hn hn' π hπ Δ hΔ ρ hρ hρu hhead Δ' hΔ' ρ' hρ' hρ'u hhead' s
  by_cases hH : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) π s
  · exact hH.isScaledHolomorphicAt_polar 0 1 (s 0 - s 1)
  · exact (h₂ (Classical.not_not.mp (mt h₁ hH))).2

end Pair

section SpehZero

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- A Speh block of length one of an irreducible unitarizable square-integrable `δ` is itself
irreducible, unitarizable and square-integrable. -/
theorem blockProperties_of_isSpehBlock_zero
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
theorem isSegmentHead_cast_of_iso {m n : ℕ} (h : m = n)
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
theorem isSegmentHead_of_isSpehBlock_zero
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
theorem IsSpehDiscretePairPoint.shift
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

section Reduction

/-- MW §I.6.2, proof of (i), printed pp. 619–620, steps (1)–(4), from MW §I.4, Lemma (i):
`DiscretePairPoleStatement` implies `SpehDiscretePairSimplePoleStatement`. For `k = 0` the
Speh block is square-integrable and §I.4 applies directly. For `k = k' + 1` the Speh block
embeds into `I((δ[a], J(δ, a + 1, b)), x)`; the operator of `(J(δ, a + 1, b), J')` is
holomorphic by the induction hypothesis and that of `(δ[a], J')` has at most the simple pole
of §I.4, which `isScaledHolomorphicAt_of_firstBlockEmbedding` carries to `(J, J')`. -/
theorem spehDiscretePairSimplePole_of_discretePairPole
    (hDP : DiscretePairPoleStatement.{uF, uV}) : SpehDiscretePairSimplePoleStatement.{uF, uV} := by
  intro p _ F ψ ν n n' hn hn' δ δ' hδ hδ' Δ hΔ ρ hρ hρu hhead Δ' hΔ' ρ' hρ' hρ'u hhead' k J
    hJ0 hJ1 hbelow s hs
  show IsScaledHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J (fun s' =>
    1 - RankinSelberg.spectralPoint F.canonicalTopologicalData.residueCardinality
      ((s' 0 - s' 1) - (s 0 - s 1))) s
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
    exact isScaledHolomorphicAt_of_discretePairPole.{uF, uV} hDP hz hc J
      (by intro i; fin_cases i; exacts [hJ0p, hJ1p]) Δ hΔ₀ ρ hρ hρu hhead₀ Δ' hΔ'₁ ρ' hρ' hρ'u
      hhead₁' s
  | succ k' =>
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
    -- The pole factor `(δ[a], J')`, at `(s₀ - (k' + 1)/2, s₁)`.
    have hΔ₁ : Δ.degree = (0 + 1) * (n₀ + 1) := by rw [hΔ, zero_add, one_mul]
    have hρ0p := blockProperties_of_isSpehBlock_zero.{uF, uV} ψ ν hn hδ hρ0
    have hhead₀ := isSegmentHead_of_isSpehBlock_zero.{uF, uV} ψ ν hn hδ hρ0 Δ hΔ hhead hΔ₁
    let w₁ : Fin 2 → ℂ := ![s 0 + spehSplitShift 0 k' 0, s 1]
    have h₁ := isScaledHolomorphicAt_of_discretePairPole.{uF, uV} (ψ := ψ) (ν := ν) hDP ha hc
      (pairBlocks ha hc (ρs 0) (J 1)) (by intro i; fin_cases i; exacts [hρ0p, hJ1p])
      Δ hΔ₁ ρ hρ hρu hhead₀ Δ' hΔ'₁ ρ' hρ' hρ'u hhead₁' w₁
    -- The holomorphic factor `(J(δ, a + 1, b), J')`, at `(s₀ + 1/2, s₁)`.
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
    have hcore := isScaledHolomorphicAt_of_firstBlockEmbedding.{uF, uV}
      ((0 + 1) * (n₀ + 1)) ((k' + 1) * (n₀ + 1)) ((0 + 1) * n') ha hb hc
      (pairBlocks (Nat.add_pos_left ha ((k' + 1) * (n₀ + 1))) hc V' (J 1))
      (by intro i; fin_cases i; exacts [hV'i, hJ1i]) ρs
      (by intro i; fin_cases i; exacts [hρ0i, hρ1i]) (spehSplitShift 0 k') f hf hfac
      (pairBlocks ha hc (ρs 0) (J 1)) rfl rfl (pairBlocks hb hc (ρs 1) (J 1)) rfl rfl s
      (analyticOnNhd_polarFactor F.canonicalTopologicalData (ι := Fin 2) 0 1 (w₁ 0 - w₁ 1)) h₁ h₂
    have hcore' := hcore.congr_fun (g' := fun s' =>
        1 - RankinSelberg.spectralPoint F.canonicalTopologicalData.residueCardinality
          ((s' 0 - s' 1) - (s 0 - s 1))) fun t => by
      simp only [w₁, Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 2
      ring
    exact (isScaledHolomorphicAt_congr hN hB hπJ (by exact HEq.rfl) (by exact HEq.rfl)
      (by exact HEq.rfl)).mpr hcore'

end Reduction

end Langlands.NormalizedIntertwining
