import Langlands.Representation.Classification.SpehNeighborRectangleLengthBound
import Langlands.Representation.Classification.MoeglinWaldspurgerAubertCorrectnessProof
import Langlands.Representation.Classification.TadicSpehHeads
import Langlands.Representation.Classification.TadicExhaustionAssembly
import Langlands.Representation.Classification.SpehUnitarizabilityProof
import Langlands.Representation.Classification.BernsteinUnitaryProductIrreducibilityProof
import Langlands.Representation.Classification.IrreducibleLanglandsHeadProductProof
import Langlands.Representation.Aubert.LanglandsHeadDuality
import Langlands.Representation.Aubert.ZelevinskyComparison

/-! # Aubert duals of products of unitary Speh representations

For unitary cuspidal data `ρ_i` and positive `A_i, B_i`, the adjusted Aubert
operator sends the class of a Langlands head of `∑ a(B_i, A_i)^(ρ_i)` to the
class of a Langlands head of the transposed sum `∑ a(A_i, B_i)^(ρ_i)`, and the
alternating operator sends it to plus or minus that class. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Classification.UnitarySpehProduct

open PadicField.TopologicalData SmoothRep GeneralLinear

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)

/-- `a` and `b` have unitarizable Langlands heads on `GL_n` exchanged by the
support-adjusted Aubert operator. -/
def UnitaryExchange (n : ℕ) (a b : T.Multisegment.{max uF uV, uF}) : Prop :=
  letI := T.topology
  ∃ (π πD : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (hπ : a.IsLanglandsHead π) (hπD : b.IsLanglandsHead πD),
    IsUnitarizable π.representation ∧ IsUnitarizable πD.representation ∧
    Aubert.adjustedOperator.{uF, uV} F T n
        (GeneralLinear.finiteLengthClass n F.Carrier π
          (hasFiniteLength_of_isIrreducible
            (MoeglinWaldspurger.langlandsHead_isIrreducible hπ))) =
      GeneralLinear.finiteLengthClass n F.Carrier πD
        (hasFiniteLength_of_isIrreducible
          (MoeglinWaldspurger.langlandsHead_isIrreducible hπD))

/-- The binary product of two irreducible unitarizable representations that are
Langlands heads of `a` and `a'` is an irreducible unitarizable Langlands head
of `a + a'`. -/
theorem binaryProduct_head {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    {a a' : T.Multisegment.{max uF uV, uF}}
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier))
    (π' : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m' F.Carrier))
    (hπ : a.IsLanglandsHead π) (hπ' : a'.IsLanglandsHead π')
    (hu : letI := T.topology; IsUnitarizable π.representation)
    (hu' : letI := T.topology; IsUnitarizable π'.representation) :
    letI := T.topology
    (a + a').IsLanglandsHead ((T.binaryNormalizedProductFunctor.{uF, max uF uV} m m').obj (π, π')) ∧
      IsUnitarizable
        ((T.binaryNormalizedProductFunctor.{uF, max uF uV} m m').obj (π, π')).representation := by
  let := T.topology
  rw [T.binaryNormalizedProductFunctor_of_pos hm hm']
  let B := BlockShape.binary m m' hm hm'
  let σ := (T.binaryPairFamilyFunctor.{uF, max uF uV} hm hm').obj (π, π')
  have hσ : ∀ i, Representation.IsIrreducible (σ i).representation ∧
      IsUnitarizable (σ i).representation := by
    intro i
    change Fin 2 at i
    fin_cases i
    · exact ⟨MoeglinWaldspurger.langlandsHead_isIrreducible hπ, hu⟩
    · exact ⟨MoeglinWaldspurger.langlandsHead_isIrreducible hπ', hu'⟩
  have hBU := bernsteinUnitaryProductIrreducibility.{uF, uV} F T (m + m') B σ hσ
  let c : Fin B.length → T.Multisegment.{max uF uV, uF} := ![a, a']
  have hc : ∀ i, (c i).IsLanglandsHead (σ i) := by
    intro i
    change Fin 2 at i
    fin_cases i
    · exact hπ
    · exact hπ'
  have hH := irreducibleLanglandsHeadProduct.{uF, uV} F T (m + m') B c σ hc hBU.1
  have hsum : (∑ i, c i) = a + a' := by
    change (∑ i : Fin 2, ![a, a'] i) = a + a'
    rw [Fin.sum_univ_two]
    rfl
  rw [hsum] at hH
  exact ⟨hH, hBU.2⟩

/-- The homogeneous inclusion into the graded Grothendieck group is injective. -/
theorem gradedInclusion_injective (n : ℕ) :
    Function.Injective (Aubert.gradedInclusion.{uF, uV} F T n) := by
  let := T.topology
  intro x y hxy
  exact DirectSum.of_injective n hxy

/-- The exchange relation is additive on binary products of positive ranks. -/
theorem UnitaryExchange.add {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    {a b a' b' : T.Multisegment.{max uF uV, uF}}
    (h : UnitaryExchange.{uF, uV} F T m a b) (h' : UnitaryExchange.{uF, uV} F T m' a' b') :
    UnitaryExchange.{uF, uV} F T (m + m') (a + a') (b + b') := by
  let := T.topology
  obtain ⟨π, πD, hπ, hπD, hu, huD, he⟩ := h
  obtain ⟨π', πD', hπ', hπD', hu', huD', he'⟩ := h'
  obtain ⟨hP, huP⟩ := binaryProduct_head F T hm hm' π π' hπ hπ' hu hu'
  obtain ⟨hPD, huPD⟩ := binaryProduct_head F T hm hm' πD πD' hπD hπD' huD huD'
  refine ⟨_, _, hP, hPD, huP, huPD, ?_⟩
  have hx := Aubert.binaryProductExactness.{uF, uV} F T
  have hl := Aubert.gradedInductionRingLaws F T hx
  let := Aubert.gradedInductionRing F T hx hl
  apply gradedInclusion_injective F T
  rw [← Aubert.gradedAdjustedOperator_homogeneous,
    ← Aubert.LanglandsHeadDuality.gradedInclusion_mul_gradedInclusion F T hx hl m m' π π'
      (hasFiniteLength_of_isIrreducible (MoeglinWaldspurger.langlandsHead_isIrreducible hπ))
      (hasFiniteLength_of_isIrreducible (MoeglinWaldspurger.langlandsHead_isIrreducible hπ')),
    Aubert.LanglandsHeadDuality.gradedAdjustedOperator_mul F T hx hl,
    Aubert.gradedAdjustedOperator_homogeneous, Aubert.gradedAdjustedOperator_homogeneous, he, he',
    Aubert.LanglandsHeadDuality.gradedInclusion_mul_gradedInclusion F T hx hl]

/-- For a unitary cuspidal datum `ρ`, Tadić's `a(n, d)^ρ` and its transpose
`a(d, n)^ρ` are exchanged. -/
theorem UnitaryExchange.tadic {ρ : T.CuspidalDatum.{max uF uV, uF}}
    (hρ : CuspidalDatum.IsUnitary T ρ) {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {N : ℕ}
    (hN : (tadicMultisegment ρ n d hd).degree = N) :
    UnitaryExchange.{uF, uV} F T N (tadicMultisegment ρ n d hd) (tadicMultisegment ρ d n hn) := by
  let := T.topology
  let x : ℝ := -((n : ℝ) + d - 2) / 2
  have hx : x + ((0 : ℤ) : ℝ) = -((n : ℝ) + d - 2) / 2 := by simp [x]
  let A := MoeglinWaldspurger.rectangle 0 (n - 1) (d - 1)
  have hrA := SpehNeighborProduct.realize_rectangle_tadic F T ρ 0 n d hn hd x hx
  have hrD := SpehNeighborProduct.realize_dual_rectangle_tadic F T ρ 0 n d hn hd x hx
  have hdeg : (tadicMultisegment ρ d n hn).degree = N := by
    rw [← hrD, MoeglinWaldspurger.realize_degree_eq_of_support_eq ρ x
      (MoeglinWaldspurger.supportPreservation (a := A)), hrA]
    exact hN
  obtain ⟨dA, π, hdA, hπ⟩ := SpehNeighborProduct.exists_isLanglandsHead F T _ hN
  obtain ⟨dD, πD, hdD, hπD⟩ := SpehNeighborProduct.exists_isLanglandsHead F T _ hdeg
  have hA : (tadicMultisegment ρ n d hd).IsLanglandsHead π := ⟨dA, hdA, hπ⟩
  have hB : (tadicMultisegment ρ d n hn).IsLanglandsHead πD := ⟨dD, hdD, hπD⟩
  obtain ⟨SA, S, hSA, hS, ⟨e⟩⟩ := exists_isSpeh_of_isLanglandsHead hρ hd hn hA
  obtain ⟨SD, S', hSD, hS', ⟨e'⟩⟩ := exists_isSpeh_of_isLanglandsHead hρ hn hd hB
  refine ⟨π, πD, hA, hB, isUnitarizable_of_isSpeh (spehUnitarizability F T) hSA hS e,
    isUnitarizable_of_isSpeh (spehUnitarizability F T) hSD hS' e', ?_⟩
  have hA' : (MoeglinWaldspurger.realize ρ x A).IsLanglandsHead π := by rw [hrA]; exact hA
  have hB' : (MoeglinWaldspurger.realize ρ x (MoeglinWaldspurger.dual A)).IsLanglandsHead πD := by
    rw [hrD]; exact hB
  exact MoeglinWaldspurger.universalAubertCorrectness.{uF, max uF uV} p F T ρ x A N π πD hA' hB'

/-- The exchange relation along a nonempty finite sum of pieces of positive rank. -/
theorem UnitaryExchange.sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i) (a b : ι → T.Multisegment.{max uF uV, uF})
    (h : ∀ i ∈ s, UnitaryExchange.{uF, uV} F T (m i) (a i) (b i)) :
    UnitaryExchange.{uF, uV} F T (∑ i ∈ s, m i) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons]
    have hmt : ∀ j ∈ t, 0 < m j := fun j hj => hm j (Finset.mem_cons_of_mem hj)
    exact UnitaryExchange.add F T (hm i (Finset.mem_cons_self i t)) (Finset.sum_pos hmt ht)
      (h i (Finset.mem_cons_self i t)) (ih hmt fun j hj => h j (Finset.mem_cons_of_mem hj))

/-- The exchange relation only depends on the rank through its value. -/
theorem UnitaryExchange.of_rank_eq {N N' : ℕ} {a b : T.Multisegment.{max uF uV, uF}}
    (h : UnitaryExchange.{uF, uV} F T N a b) (hN : N = N') :
    UnitaryExchange.{uF, uV} F T N' a b := hN ▸ h

/-- The degree of Tadić's `a(n, d)^ρ` is positive for positive `n` and `d`. -/
theorem tadicMultisegment_degree_pos (ρ : T.CuspidalDatum.{max uF uV, uF}) {n d : ℕ}
    (hn : 0 < n) (hd : 0 < d) : 0 < (tadicMultisegment ρ n d hd).degree := by
  rw [tadicMultisegment_degree]
  exact Nat.mul_pos hn (Nat.mul_pos hd ρ.rank_pos)

/-- The degree of a finite sum of multisegments is the sum of their degrees. -/
theorem multisegment_degree_sum {ι : Type*} (s : Finset ι)
    (a : ι → T.Multisegment.{max uF uV, uF}) :
    (∑ i ∈ s, a i).degree = ∑ i ∈ s, (a i).degree := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [Multisegment.degree]
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    simp [Multisegment.degree, Multiset.map_add, Multiset.sum_add]

/-- For unitary cuspidal data, a nonempty finite sum of Tadić multisegments
`a(n_i, d_i)^(ρ_i)` and the sum of the transposes `a(d_i, n_i)^(ρ_i)` are exchanged. -/
theorem UnitaryExchange.tadicSum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (ρ : ι → T.CuspidalDatum.{max uF uV, uF}) (hρ : ∀ i ∈ s, CuspidalDatum.IsUnitary T (ρ i))
    (n d : ι → ℕ) (hn : ∀ i, 0 < n i) (hd : ∀ i, 0 < d i) {N : ℕ}
    (hN : (∑ i ∈ s, tadicMultisegment (ρ i) (n i) (d i) (hd i)).degree = N) :
    UnitaryExchange.{uF, uV} F T N (∑ i ∈ s, tadicMultisegment (ρ i) (n i) (d i) (hd i))
      (∑ i ∈ s, tadicMultisegment (ρ i) (d i) (n i) (hn i)) := by
  refine (UnitaryExchange.sum F T s hs (fun i => (tadicMultisegment (ρ i) (n i) (d i) (hd i)).degree)
    (fun i _ => tadicMultisegment_degree_pos F T (ρ i) (hn i) (hd i)) _ _
    (fun i hi => UnitaryExchange.tadic F T (hρ i hi) (hn i) (hd i) rfl)).of_rank_eq F T ?_
  rw [← multisegment_degree_sum, hN]

/-- The exchange relation gives the adjusted Aubert dual of every Langlands head. -/
theorem UnitaryExchange.adjustedOperator_eq {N : ℕ} {a b : T.Multisegment.{max uF uV, uF}}
    (h : UnitaryExchange.{uF, uV} F T N a b)
    (π πD : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier))
    (hπ : a.IsLanglandsHead π) (hπD : b.IsLanglandsHead πD)
    (hf : letI := T.topology; π.HasFiniteLength)
    (hfD : letI := T.topology; πD.HasFiniteLength) :
    letI := T.topology
    Aubert.adjustedOperator.{uF, uV} F T N (finiteLengthClass N F.Carrier π hf) =
      finiteLengthClass N F.Carrier πD hfD := by
  let := T.topology
  obtain ⟨π₀, πD₀, hπ₀, hπD₀, -, -, he⟩ := h
  obtain ⟨e⟩ := (multisegmentHeadClassification.{uF, uV} F T N a a π π₀ hπ hπ₀).mp rfl
  obtain ⟨e'⟩ := (multisegmentHeadClassification.{uF, uV} F T N b b πD πD₀ hπD hπD₀).mp rfl
  have h1 : finiteLengthClass N F.Carrier π hf =
      finiteLengthClass N F.Carrier π₀ (hasFiniteLength_of_isIrreducible
        (MoeglinWaldspurger.langlandsHead_isIrreducible hπ₀)) :=
    FiniteLengthGrothendieckGroup.ofObject_eq_of_iso e
  have h2 : finiteLengthClass N F.Carrier πD hfD =
      finiteLengthClass N F.Carrier πD₀ (hasFiniteLength_of_isIrreducible
        (MoeglinWaldspurger.langlandsHead_isIrreducible hπD₀)) :=
    FiniteLengthGrothendieckGroup.ofObject_eq_of_iso e'
  rw [h1, h2, he]

/-- The ordinary alternating Aubert operator sends the class of a Langlands
head of `a` to plus or minus the class of a Langlands head of `b`. -/
theorem UnitaryExchange.alternatingOperator_eq {N : ℕ} {a b : T.Multisegment.{max uF uV, uF}}
    (h : UnitaryExchange.{uF, uV} F T N a b)
    (π πD : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier))
    (hπ : a.IsLanglandsHead π) (hπD : b.IsLanglandsHead πD)
    (hf : letI := T.topology; π.HasFiniteLength)
    (hfD : letI := T.topology; πD.HasFiniteLength) :
    letI := T.topology
    Aubert.alternatingOperator.{uF, uV} F T N (finiteLengthClass N F.Carrier π hf) =
        finiteLengthClass N F.Carrier πD hfD ∨
      Aubert.alternatingOperator.{uF, uV} F T N (finiteLengthClass N F.Carrier π hf) =
        -finiteLengthClass N F.Carrier πD hfD := by
  let := T.topology
  have hirr := MoeglinWaldspurger.langlandsHead_isIrreducible hπ
  have hadj := h.adjustedOperator_eq F T π πD hπ hπD hf hfD
  rw [Aubert.adjustedOperator_irreducible F T N π hirr] at hadj
  rcases Aubert.supportSign_eq_one_or_neg_one F T N (π.irreducibleIsoClass hirr) with hs | hs
  · left
    rw [hs, one_smul] at hadj
    exact hadj
  · right
    rw [hs, neg_one_smul] at hadj
    rw [← hadj, neg_neg]

/-- A multisegment with a Langlands head on `GL_N` has degree `N`. -/
theorem degree_eq_of_isLanglandsHead {N : ℕ} {a : T.Multisegment.{max uF uV, uF}}
    {π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)}
    (hπ : a.IsLanglandsHead π) : a.degree = N := by
  obtain ⟨dA, hdA, -⟩ := hπ
  rw [← hdA]
  exact dA.multisegment_degree

/-- Let `ρ_i` be unitary cuspidal data and `A_i, B_i` positive integers, and let
`π`, `πD` on `GL_N`, `N > 0`, be Langlands heads of `∑ a(B_i, A_i)^(ρ_i)` and of
`∑ a(A_i, B_i)^(ρ_i)`. Then the adjusted Aubert operator sends the class of `π`
to the class of `πD`. -/
theorem adjustedOperator_tadicSum {r : ℕ} (ρ : Fin r → T.CuspidalDatum.{max uF uV, uF})
    (hρ : ∀ i, CuspidalDatum.IsUnitary T (ρ i)) (A B : Fin r → ℕ) (hA : ∀ i, 0 < A i)
    (hB : ∀ i, 0 < B i) {N : ℕ} (hN : 0 < N)
    (π πD : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier))
    (hπ : (∑ i, tadicMultisegment (ρ i) (B i) (A i) (hA i)).IsLanglandsHead π)
    (hπD : (∑ i, tadicMultisegment (ρ i) (A i) (B i) (hB i)).IsLanglandsHead πD)
    (hf : letI := T.topology; π.HasFiniteLength)
    (hfD : letI := T.topology; πD.HasFiniteLength) :
    letI := T.topology
    Aubert.adjustedOperator.{uF, uV} F T N (finiteLengthClass N F.Carrier π hf) =
      finiteLengthClass N F.Carrier πD hfD := by
  have hdeg := degree_eq_of_isLanglandsHead F T hπ
  have hs : (Finset.univ : Finset (Fin r)).Nonempty := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hdeg
      simp [Multisegment.degree] at hdeg
      omega
    · exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩
  exact (UnitaryExchange.tadicSum F T Finset.univ hs ρ (fun i _ => hρ i) B A hB hA
    hdeg).adjustedOperator_eq F T π πD hπ hπD hf hfD

/-- Under the hypotheses of `adjustedOperator_tadicSum`, the ordinary alternating
Aubert operator sends the class of `π` to plus or minus the class of `πD`. -/
theorem alternatingOperator_tadicSum {r : ℕ} (ρ : Fin r → T.CuspidalDatum.{max uF uV, uF})
    (hρ : ∀ i, CuspidalDatum.IsUnitary T (ρ i)) (A B : Fin r → ℕ) (hA : ∀ i, 0 < A i)
    (hB : ∀ i, 0 < B i) {N : ℕ} (hN : 0 < N)
    (π πD : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier))
    (hπ : (∑ i, tadicMultisegment (ρ i) (B i) (A i) (hA i)).IsLanglandsHead π)
    (hπD : (∑ i, tadicMultisegment (ρ i) (A i) (B i) (hB i)).IsLanglandsHead πD)
    (hf : letI := T.topology; π.HasFiniteLength)
    (hfD : letI := T.topology; πD.HasFiniteLength) :
    letI := T.topology
    Aubert.alternatingOperator.{uF, uV} F T N (finiteLengthClass N F.Carrier π hf) =
        finiteLengthClass N F.Carrier πD hfD ∨
      Aubert.alternatingOperator.{uF, uV} F T N (finiteLengthClass N F.Carrier π hf) =
        -finiteLengthClass N F.Carrier πD hfD := by
  have hdeg := degree_eq_of_isLanglandsHead F T hπ
  have hs : (Finset.univ : Finset (Fin r)).Nonempty := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hdeg
      simp [Multisegment.degree] at hdeg
      omega
    · exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩
  exact (UnitaryExchange.tadicSum F T Finset.univ hs ρ (fun i _ => hρ i) B A hB hA
    hdeg).alternatingOperator_eq F T π πD hπ hπD hf hfD

end Langlands.Classification.UnitarySpehProduct
