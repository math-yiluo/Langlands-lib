import Langlands.Representation.NormalizedIntertwining.SpehBlockUnitarizability
import Langlands.Representation.NormalizedIntertwining.SpehPairDominationInputs
import Langlands.Representation.NormalizedIntertwining.SpehBlockPairFactors
import Langlands.Representation.NormalizedIntertwining.SpehBlockImage
import Langlands.Representation.NormalizedIntertwining.SpehBlockQuotientData
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImageReduction
import Langlands.Representation.NormalizedIntertwining.CocycleRegular
import Langlands.Representation.NormalizedIntertwining.ThreeBlockSplitDescent
import Langlands.Representation.NormalizedIntertwining.SpehBlockSplitEmbedding
import Langlands.Representation.RankinSelberg.LanglandsPairEpsilonBlockExistence
import Langlands.Representation.Classification.HeadTargetTransport
import Langlands.Representation.Classification.SegmentSocleDecreasingHead
import Langlands.Automorphic.AssociatedGammaLocalLink

/-!
# Pair factors of split Speh blocks

Speh blocks as centered quotients, and the splitting of the Rankin–Selberg factors of a pair
of Speh blocks along `J(δ, a, b) ⊂ J(δ, a, c) × J(δ, c + 1, b)` (MW §I.6.3, printed p. 623).
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

set_option maxHeartbeats 1000000 in
/-- At the centered exponents, the longest-operator image is isomorphic to the Speh quotient.
The centered exponents of a Speh datum are strictly decreasing, so the strict chamber of
MW §I.2 (1) (`strictLanglandsQuotientImage`) applies. -/
theorem exists_normalizedValue_range_equiv_speh_of_strict
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (d : Classification.SpehDatum.{uF, uV} F F.canonicalTopologicalData)
    (S : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier))
    (hS : d.IsSpeh S) :
    ∃ A, IsNormalizedValue F ψ ν
        (B := BlockShape.uniform d.length d.rank d.rank_pos)
        Fin.revPerm (fun _ => d.delta) (fun j => (d.exponent j : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv S.representation) := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let B := BlockShape.uniform d.length d.rank d.rank_pos
  let s : Fin B.length → ℂ := fun j => (d.exponent j : ℂ)
  have hs : StrictAnti (fun j => (s j).re) := by
    intro i j hij
    change i.val < j.val at hij
    have h : (i.val : ℝ) < j.val := by exact_mod_cast hij
    simp only [s, Complex.ofReal_re, Classification.SpehDatum.exponent]
    linarith
  obtain ⟨hirr, hunit, hsq⟩ := hS.1
  obtain ⟨⟨P, hP, hreg⟩, hhead⟩ :=
    strictLanglandsQuotientImage.{uF, uV} p F ψ ν d.degree B (fun _ => d.delta)
      (fun _ => ⟨hirr, hsq.isAdmissible, hunit, hsq⟩) s hs
  let A := P.value s
  have hA : IsNormalizedValue F ψ ν (B := B) Fin.revPerm (fun _ => d.delta) s A :=
    ⟨P, hP, hreg, rfl⟩
  obtain ⟨hirrR, q, hq, _⟩ := hhead A hA
  let I := induced T B (fun _ => d.delta) s
  let R : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier) :=
    SmoothRep.of _ (isSmooth_of_surjective q hq I.isSmooth)
  have hquot : Classification.IsIrreducibleQuotient I.representation R.representation :=
    ⟨hirrR, q, hq⟩
  have hI : d.centeredInduced = I := twistedProductInduced_eq_induced_real T B _ d.exponent
  have hquotS : Classification.IsIrreducibleQuotient d.centeredInduced.representation
      R.representation := by
    rw [hI]
    exact hquot
  obtain ⟨e⟩ := hS.2.2 R hquotS
  exact ⟨A, hA, ⟨SmoothRep.equivOfIso e⟩⟩

end Langlands.NormalizedIntertwining

namespace Langlands.Classification.SpehDatum

open GeneralLinear PadicField.TopologicalData _root_.CategoryTheory HarmonicAnalysis
  NormalizedIntertwining

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- The standard module of a Speh datum with ascending exponents. -/
private abbrev strictAscendingInduced (d : SpehDatum.{uF, uV} F T) :
    letI := T.topology
    SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier) :=
  T.twistedProductInduced (BlockShape.uniform d.length d.rank d.rank_pos)
    (fun _ => d.delta) (fun i => -d.exponent i)

private theorem reversedInduced_eq_strictAscending (d : SpehDatum.{uF, uV} F T) :
    let B := BlockShape.uniform d.length d.rank d.rank_pos
    induced T (permutedShape B Fin.revPerm) (permutedBlocks Fin.revPerm (fun _ => d.delta))
      (permutedParameter Fin.revPerm (fun i => (d.exponent i : ℂ))) =
        d.strictAscendingInduced := by
  let B := BlockShape.uniform d.length d.rank d.rank_pos
  let s : Fin B.length → ℝ := fun i => -d.exponent i
  have hparam : (fun i : Fin B.length => (d.exponent i.rev : ℂ)) =
      fun i => (s i : ℂ) :=
    funext fun i => congrArg Complex.ofReal (SpehDatum.exponent_rev F T d i)
  exact (congrArg (induced T B (fun _ => d.delta)) hparam).trans
    (twistedProductInduced_eq_induced_real T B (fun _ => d.delta) s).symm

private theorem exists_strictAscendingEmbedding
    (d : SpehDatum.{uF, uV} F F.canonicalTopologicalData)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (S : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier))
    (hS : d.IsSpeh S) :
    letI := F.canonicalTopologicalData.topology
    ∃ j : S.representation.IntertwiningMap d.strictAscendingInduced.representation,
      Function.Injective j := by
  let := F.canonicalTopologicalData.topology
  let B := BlockShape.uniform d.length d.rank d.rank_pos
  let J := induced F.canonicalTopologicalData (permutedShape B Fin.revPerm)
    (permutedBlocks Fin.revPerm (fun _ => d.delta))
    (permutedParameter Fin.revPerm (fun i => (d.exponent i : ℂ)))
  let P (X : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier)) :=
    ∃ j : S.representation.IntertwiningMap X.representation, Function.Injective j
  obtain ⟨A, _, ⟨e⟩⟩ := exists_normalizedValue_range_equiv_speh_of_strict ψ ν d S hS
  let inc := Intertwining.subtypeIntertwiner A.range
  have hJ : P J := ⟨inc.comp e.symm.toIntertwiningMap,
    Subtype.val_injective.comp e.symm.injective⟩
  have hEq : J = d.strictAscendingInduced := d.reversedInduced_eq_strictAscending
  exact Eq.mp (congrArg P hEq) hJ

private theorem dual_strictAscendingInduced_equiv (d : SpehDatum.{uF, uV} F T)
    (hd : d.IsDiscreteSeries) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup d.degree
    Nonempty (d.strictAscendingInduced.contragredient.representation.Equiv
      d.dual.centeredInduced.representation) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup d.degree
  let B := BlockShape.uniform d.length d.rank d.rank_pos
  let s : Fin B.length → ℝ := fun i => -d.exponent i
  obtain ⟨E⟩ := twistedProductOrdinaryDual.{uF, max uF uV} F T d.degree d.degree_pos B
    (fun _ => d.delta) s (fun _ => hd.2.2.isAdmissible)
  have hneg : (fun i => -s i) = d.exponent := funext fun _ => neg_neg _
  have hEq : T.twistedProductInduced B (fun _ => d.dual.delta) (fun i => -s i) =
      d.dual.centeredInduced :=
    congrArg (T.twistedProductInduced B (fun _ => d.dual.delta)) hneg
  exact ⟨E.trans (SmoothRep.equivOfIso (eqToIso hEq))⟩

/-- The smooth dual of the Speh quotient is a quotient of the centered standard module built
from the smooth dual discrete-series block. This is `SpehDatum.dual_isIrreducibleQuotient`
with the strict chamber of MW §I.2 (1) (`strictLanglandsQuotientImage`) in place of
`LanglandsQuotientImageStatement`. -/
theorem dual_isIrreducibleQuotient_of_strict
    (d : SpehDatum.{uF, uV} F F.canonicalTopologicalData)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (S : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier))
    (hS : d.IsSpeh S) :
    letI := F.canonicalTopologicalData.topology
    letI := F.canonicalTopologicalData.generalLinearTopologicalGroup d.degree
    IsIrreducibleQuotient d.dual.centeredInduced.representation
      S.contragredient.representation := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.generalLinearTopologicalGroup d.degree
  have hcof := compactOpen_cofinal F T d.degree
  have hSadm := (CuspidalSupport.cuspidalEmbedding F T d.degree S hS.2.1.1).1
  obtain ⟨j, hj⟩ := d.exists_strictAscendingEmbedding ψ ν S hS
  obtain ⟨E⟩ := d.dual_strictAscendingInduced_equiv hS.1
  have hq := contragredientMap_surjective_of_injective_of_compact_cofinal hcof
    S.isSmooth d.strictAscendingInduced.isSmooth j hj
  exact ⟨(S.isIrreducible_contragredient_iff hcof hSadm).mpr hS.2.1.1,
    (contragredientMap j).comp E.symm.toIntertwiningMap, hq.comp E.symm.surjective⟩

end Langlands.Classification.SpehDatum

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear HarmonicAnalysis Classification PadicField.TopologicalData
  RankinSelberg _root_.Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

section Datum

theorem spehBlockDatum_exponent {n : ℕ} (hn : 0 < n)
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)) (k : ℕ) (j : Fin (k + 1)) :
    (spehBlockDatum hn δ k).exponent j = (k : ℝ) / 2 - (j : ℕ) := by
  simp only [SpehDatum.exponent, spehBlockDatum]
  push_cast
  ring

/-- The centered induced representation of `spehBlockDatum` is the induced representation at
the exponents `k/2 - j`. -/
theorem centeredInduced_spehBlockDatum {n : ℕ} (hn : 0 < n)
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)) (k : ℕ) :
    (spehBlockDatum hn δ k).centeredInduced =
      induced F.canonicalTopologicalData (BlockShape.uniform (k + 1) n hn) (fun _ => δ)
        (fun j => (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) := by
  have h := twistedProductInduced_eq_induced_real F.canonicalTopologicalData
    (BlockShape.uniform (k + 1) n hn) (fun _ => δ) (spehBlockDatum hn δ k).exponent
  refine h.trans ?_
  congr 1
  funext j
  exact congrArg Complex.ofReal (spehBlockDatum_exponent hn δ k j)

/-- A representation that is the irreducible head of the induced representation at the
exponents `k/2 - j` is the Speh quotient of `spehBlockDatum`. -/
theorem isSpeh_of_isIrreducibleHead {n : ℕ} (hn : 0 < n)
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {k : ℕ} (hδ : (spehBlockDatum hn δ k).IsDiscreteSeries)
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * n) F.Carrier)}
    (hH : letI := F.canonicalTopologicalData.topology
      IsIrreducibleHead
        (induced F.canonicalTopologicalData (BlockShape.uniform (k + 1) n hn) (fun _ => δ)
          (fun j => (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ))).representation V.representation) :
    (spehBlockDatum hn δ k).IsSpeh V := by
  let := F.canonicalTopologicalData.topology
  have hI := centeredInduced_spehBlockDatum hn δ k
  refine ⟨hδ, ?_, ?_⟩
  · rw [hI]
    obtain ⟨hirr, q, hq, _⟩ := hH
    exact ⟨hirr, q, hq⟩
  · intro π' hπ'
    rw [hI] at hπ'
    obtain ⟨hirr, q, hq⟩ := hπ'
    obtain ⟨e⟩ := hH.nonempty_equiv_of_quotient hirr q hq
    exact ⟨SmoothRep.mkIso e⟩

/-- A Speh block in the sense of `IsSpehBlock` is the
Speh quotient of its centered datum. -/
theorem isSpeh_of_isSpehBlock
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (hn : 0 < n)
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (hδ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    {k : ℕ}
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * n) F.Carrier)}
    (hV : IsSpehBlock F ψ ν hn δ k V) : (spehBlockDatum hn δ k).IsSpeh V := by
  let := F.canonicalTopologicalData.topology
  refine isSpeh_of_isIrreducibleHead hn hδ ?_
  refine hV.elim fun A hA => ?_
  refine hA.2.elim fun φ => ?_
  have hs : StrictAnti (fun j : Fin (k + 1) => ((((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)).re) := by
    intro i j hij
    change i.val < j.val at hij
    have h : (i.val : ℝ) < j.val := by exact_mod_cast hij
    simp only [Complex.ofReal_re]
    linarith
  have hLQI := strictLanglandsQuotientImage.{uF, uV} p F ψ ν ((k + 1) * n)
    (BlockShape.uniform (k + 1) n hn) (fun _ => δ)
    (fun _ => ⟨hδ.1, hδ.2.2.isAdmissible, hδ.2.1, hδ.2.2⟩)
    (fun j => (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) hs
  exact (hLQI.2 A hA.1).of_targetEquiv φ

end Datum

section FineFactors

/-- Irreducible essentially square-integrable representations of positive ranks have a
Rankin–Selberg `L`-polynomial. -/
theorem exists_padicRankLPolynomial_of_essentiallySquareIntegrable
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (ρ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier))
    (hπ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible π.representation)
    (hρ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible ρ.representation)
    (hπs : letI := F.canonicalTopologicalData.topology
      F.canonicalTopologicalData.IsEssentiallySquareIntegrable π.representation)
    (hρs : letI := F.canonicalTopologicalData.topology
      F.canonicalTopologicalData.IsEssentiallySquareIntegrable ρ.representation) :
    letI := F.canonicalTopologicalData.topology
    ∃ P : ℂ[X], IsPadicRankLPolynomial F ψ ν.val π.representation ρ.representation P := by
  let := F.canonicalTopologicalData.topology
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  let d := SquareIntegrableLanglandsDatum.single hn π hπ hπs
  let e := SquareIntegrableLanglandsDatum.single ht ρ hρ hρs
  have hd : d.IsLanglandsQuotient π :=
    SquareIntegrableLanglandsDatum.single_isLanglandsQuotient hn π hπ hπs π
      (Representation.Equiv.refl _)
  have he : e.IsLanglandsQuotient ρ :=
    SquareIntegrableLanglandsDatum.single_isLanglandsQuotient ht ρ hρ hρs ρ
      (Representation.Equiv.refl _)
  obtain ⟨_, Q, _, hQ, _⟩ := squareIntegrableDataLFactor.{uF, max uF uV, max uF uV}
    p F ψ ν r s d e π ρ hd he
  exact ⟨Q ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩, hQ _ _⟩

end FineFactors

section FactorSplitting

/-- Two double products over pairs of rows and columns multiply termwise. -/
theorem prod_prod_mul_prod_prod {ι κ : Type*} [Fintype ι] [Fintype κ] (u v : ι → κ → ℂ) :
    (∏ i, ∏ j, u i j) * (∏ i, ∏ j, v i j) = ∏ i, ∏ j, (u i j * v i j) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_mul_distrib.symm

/-- If the differences `a i - b j` are, with multiplicity, the differences `y₁ + a₁ i - b₁ j`
together with the differences `y₂ + a₂ i - b₂ j`, then the products of any function at the
shifted differences `s + a i - b j` split in the same way. -/
theorem prod_prod_shift_split {ι κ ι₁ κ₁ ι₂ κ₂ : Type*} [Fintype ι] [Fintype κ] [Fintype ι₁]
    [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    {a : ι → ℂ} {b : κ → ℂ} {a₁ : ι₁ → ℂ} {b₁ : κ₁ → ℂ} {a₂ : ι₂ → ℂ} {b₂ : κ₂ → ℂ}
    {y₁ y₂ : ℂ}
    (hsplit : ∀ g : ℂ → ℂ, ∏ i, ∏ j, g (a i - b j) =
      (∏ i, ∏ j, g (y₁ + a₁ i - b₁ j)) * ∏ i, ∏ j, g (y₂ + a₂ i - b₂ j))
    (f : ℂ → ℂ) {s t₁ t₂ : ℂ} (ht₁ : t₁ = s + y₁) (ht₂ : t₂ = s + y₂) :
    (∏ i, ∏ j, f (t₁ + a₁ i - b₁ j)) * (∏ i, ∏ j, f (t₂ + a₂ i - b₂ j)) =
      ∏ i, ∏ j, f (s + a i - b j) := by
  subst ht₁ ht₂
  have h := hsplit (fun w => f (s + w))
  have e₁ : ∀ t c d : ℂ, s + (t + c - d) = s + t + c - d := fun _ _ _ => by ring
  have e₀ : ∀ c d : ℂ, s + (c - d) = s + c - d := fun _ _ => by ring
  simp only [e₁] at h
  simp only [e₀] at h
  exact h.symm

/-- Let `S, S₁, S₂` be Speh quotients for `(δ, k + 1)`,
`(δ, k₁ + 1)`, `(δ, k₂ + 1)` and `R, R₁, R₂` Speh quotients for `(δ', k' + 1)`, `(δ', k'₁ + 1)`,
`(δ', k'₂ + 1)`. If the exponent differences of `(S, R)` are those of `(S₁, R₁)` shifted by `y₁`
together with those of `(S₂, R₂)` shifted by `y₂`, then the pair factors of `(S, R^∨)` split as
those of `(S₁, R₁^∨)` at `z + y₁` times those of `(S₂, R₂^∨)` at `z + y₂`. -/
theorem isPairFactorSplitting_of_isSpeh
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {δ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n' F.Carrier)}
    {k k₁ k₂ k' k'₁ k'₂ : ℕ}
    {S : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * n) F.Carrier)}
    {S₁ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k₁ + 1) * n) F.Carrier)}
    {S₂ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k₂ + 1) * n) F.Carrier)}
    {R : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k' + 1) * n') F.Carrier)}
    {R₁ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k'₁ + 1) * n') F.Carrier)}
    {R₂ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k'₂ + 1) * n') F.Carrier)}
    (hS : (spehBlockDatum hn δ k).IsSpeh S) (hS₁ : (spehBlockDatum hn δ k₁).IsSpeh S₁)
    (hS₂ : (spehBlockDatum hn δ k₂).IsSpeh S₂) (hR : (spehBlockDatum hn' δ' k').IsSpeh R)
    (hR₁ : (spehBlockDatum hn' δ' k'₁).IsSpeh R₁) (hR₂ : (spehBlockDatum hn' δ' k'₂).IsSpeh R₂)
    {y₁ y₂ : ℂ}
    (hsplit : ∀ g : ℂ → ℂ,
      ∏ i : Fin (k + 1), ∏ j : Fin (k' + 1),
          g (((spehBlockDatum hn δ k).exponent i : ℂ) -
            ((spehBlockDatum hn' δ' k').exponent j : ℂ)) =
        (∏ i : Fin (k₁ + 1), ∏ j : Fin (k'₁ + 1),
          g (y₁ + ((spehBlockDatum hn δ k₁).exponent i : ℂ) -
            ((spehBlockDatum hn' δ' k'₁).exponent j : ℂ))) *
        ∏ i : Fin (k₂ + 1), ∏ j : Fin (k'₂ + 1),
          g (y₂ + ((spehBlockDatum hn δ k₂).exponent i : ℂ) -
            ((spehBlockDatum hn' δ' k'₂).exponent j : ℂ))) :
    IsPairFactorSplitting.{uF, uV} F ψ ν S
      (letI := F.canonicalTopologicalData.topology
       letI := F.canonicalTopologicalData.generalLinearTopologicalGroup ((k' + 1) * n')
       R.contragredient)
      S₁
      (letI := F.canonicalTopologicalData.topology
       letI := F.canonicalTopologicalData.generalLinearTopologicalGroup ((k'₁ + 1) * n')
       R₁.contragredient)
      S₂
      (letI := F.canonicalTopologicalData.topology
       letI := F.canonicalTopologicalData.generalLinearTopologicalGroup ((k'₂ + 1) * n')
       R₂.contragredient)
      y₁ y₂ := by
  let := F.canonicalTopologicalData.topology
  have hq := F.canonicalTopologicalData.residueCardinality_gt_one
  have he := (spehBlockDatum hn' δ' k').dual_isDiscreteSeries hR.1
  have he₁ := (spehBlockDatum hn' δ' k'₁).dual_isDiscreteSeries hR₁.1
  have he₂ := (spehBlockDatum hn' δ' k'₂).dual_isDiscreteSeries hR₂.1
  have hRq := (spehBlockDatum hn' δ' k').dual_isIrreducibleQuotient_of_strict ψ ν R hR
  have hR₁q := (spehBlockDatum hn' δ' k'₁).dual_isIrreducibleQuotient_of_strict ψ ν R₁ hR₁
  have hR₂q := (spehBlockDatum hn' δ' k'₂).dual_isIrreducibleQuotient_of_strict ψ ν R₂ hR₂
  obtain ⟨Pf, hPf⟩ := exists_padicRankLPolynomial_of_essentiallySquareIntegrable ψ ν hn hn' δ
    (spehBlockDatum hn' δ' k').dual.delta hS.1.1 he.1
    hS.1.2.2.isEssentiallySquareIntegrable he.2.2.isEssentiallySquareIntegrable
  obtain ⟨b, hb⟩ := RankinSelberg.essentiallySquareIntegrable_epsilonFactorExists F ψ ν hn hn' δ
    (spehBlockDatum hn' δ' k').dual.delta hS.1.1
    hS.1.2.2.isEssentiallySquareIntegrable he.1 he.2.2.isEssentiallySquareIntegrable
  intro P P₁ P₂ ε ε₁ ε₂ hP hε hP₁ hε₁ hP₂ hε₂
  have L := fun s => IsBlockPairLPolynomial.eval_eq_prod_of_centeredQuotients F ψ ν
    (d := spehBlockDatum hn δ k) (e := (spehBlockDatum hn' δ' k').dual) hP hS.1 he hS.2.1 hRq hPf s
  have L₁ := fun s => IsBlockPairLPolynomial.eval_eq_prod_of_centeredQuotients F ψ ν
    (d := spehBlockDatum hn δ k₁) (e := (spehBlockDatum hn' δ' k'₁).dual) hP₁ hS₁.1 he₁ hS₁.2.1
      hR₁q hPf s
  have L₂ := fun s => IsBlockPairLPolynomial.eval_eq_prod_of_centeredQuotients F ψ ν
    (d := spehBlockDatum hn δ k₂) (e := (spehBlockDatum hn' δ' k'₂).dual) hP₂ hS₂.1 he₂ hS₂.2.1
      hR₂q hPf s
  have E := fun s => IsBlockPairEpsilonFactor.monomial_eq_prod_of_centeredQuotients F ψ ν
    (d := spehBlockDatum hn δ k) (e := (spehBlockDatum hn' δ' k').dual) hε hS.1 he hS.2.1 hRq hb s
  have E₁ := fun s => IsBlockPairEpsilonFactor.monomial_eq_prod_of_centeredQuotients F ψ ν
    (d := spehBlockDatum hn δ k₁) (e := (spehBlockDatum hn' δ' k'₁).dual) hε₁ hS₁.1 he₁ hS₁.2.1
      hR₁q hb s
  have E₂ := fun s => IsBlockPairEpsilonFactor.monomial_eq_prod_of_centeredQuotients F ψ ν
    (d := spehBlockDatum hn δ k₂) (e := (spehBlockDatum hn' δ' k'₂).dual) hε₂ hS₂.1 he₂ hS₂.2.1
      hR₂q hb s
  obtain ⟨c, hc⟩ := RankinSelberg.eval_spectralPoint_ne_zero_of_ne_zero hq hP.ne_zero
  refine ⟨c, fun z hz => ⟨hc _ ?_, ?_, ?_⟩⟩
  · simp only [Complex.add_re, Complex.one_re]
    linarith
  · rw [L₁, L₂, L]
    exact prod_prod_shift_split hsplit
      (fun w => Pf.eval (spectralPoint F.canonicalTopologicalData.residueCardinality w))
      (by ring) (by ring)
  · rw [L₁, L₂, L, E₁, E₂, E, prod_prod_mul_prod_prod, prod_prod_mul_prod_prod,
      prod_prod_mul_prod_prod]
    exact prod_prod_shift_split hsplit
      (fun w => Pf.eval (spectralPoint F.canonicalTopologicalData.residueCardinality w) *
        epsilonMonomial F.canonicalTopologicalData.residueCardinality b.1 b.2 w) rfl rfl

end FactorSplitting

section ExponentSplits

/-- The exponents `k/2 - i` of a segment of length `k + 1`, `k = k₁ + k₂ + 1`, are the
exponents `k₁/2 - i` shifted by `-(k₂ + 1)/2` together with the exponents `k₂/2 - i`
shifted by `(k₁ + 1)/2`. -/
theorem prod_spehRows_split (k₁ k₂ : ℕ) (G : ℂ → ℂ) :
    ∏ i : Fin (k₁ + k₂ + 1 + 1), G ((((k₁ + k₂ + 1 : ℕ) : ℝ) / 2 - (i : ℕ) : ℝ) : ℂ) =
      (∏ i : Fin (k₁ + 1), G (spehSplitShift k₁ k₂ 0 + (((k₁ : ℝ) / 2 - (i : ℕ) : ℝ) : ℂ))) *
        ∏ i : Fin (k₂ + 1), G (spehSplitShift k₁ k₂ 1 + (((k₂ : ℝ) / 2 - (i : ℕ) : ℝ) : ℂ)) := by
  rw [Fin.prod_univ_eq_prod_range
      (fun i => G ((((k₁ + k₂ + 1 : ℕ) : ℝ) / 2 - (i : ℝ) : ℝ) : ℂ)),
    Fin.prod_univ_eq_prod_range
      (fun i => G (spehSplitShift k₁ k₂ 0 + (((k₁ : ℝ) / 2 - (i : ℝ) : ℝ) : ℂ))),
    Fin.prod_univ_eq_prod_range
      (fun i => G (spehSplitShift k₁ k₂ 1 + (((k₂ : ℝ) / 2 - (i : ℝ) : ℝ) : ℂ))),
    show k₁ + k₂ + 1 + 1 = (k₂ + 1) + (k₁ + 1) by ring, Finset.prod_range_add]
  refine (mul_comm _ _).trans ?_
  congr 1
  · refine Finset.prod_congr rfl fun i _ => congrArg G ?_
    simp only [spehSplitShift, Matrix.cons_val_zero]
    push_cast
    ring
  · refine Finset.prod_congr rfl fun i _ => congrArg G ?_
    simp only [spehSplitShift, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast
    ring

/-- The exponents `(k' + 1)/2 - j` of a segment of length `k' + 2` are the exponent `0` of a
segment of length one shifted by `-(k' + 1)/2` together with the exponents `k'/2 - j`
shifted by `1/2`, written as differences `a - e_j`. -/
theorem prod_spehColumns_split (k' : ℕ) (a : ℂ) (g : ℂ → ℂ) :
    ∏ j : Fin (k' + 1 + 1), g (a - ((((k' + 1 : ℕ) : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) =
      (∏ j : Fin (0 + 1),
        g (-spehSplitShift 0 k' 0 + a - ((((0 : ℕ) : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ))) *
        ∏ j : Fin (k' + 1),
          g (-spehSplitShift 0 k' 1 + a - (((k' : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) := by
  rw [Fin.prod_univ_succ (n := 0), Fin.prod_univ_zero, mul_one,
    Fin.prod_univ_castSucc (n := k' + 1)]
  refine (mul_comm _ _).trans ?_
  congr 1
  · refine congrArg g ?_
    simp only [spehSplitShift, Matrix.cons_val_zero, Fin.val_last, Fin.val_zero]
    push_cast
    ring
  · refine Finset.prod_congr rfl fun j _ => congrArg g ?_
    simp only [spehSplitShift, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.val_castSucc]
    push_cast
    ring

end ExponentSplits

section SpehSplits

/-- MW §I.6.3, printed p. 623, the factors behind `J(δ, a, b) ⊂ J(δ, a, c) × J(δ, c + 1, b)`:
for Speh quotients `S`, `S₁`, `S₂` of `(δ, k₁ + k₂ + 2)`,
`(δ, k₁ + 1)`, `(δ, k₂ + 1)` and `R` of `(δ', k' + 1)`, the pair factors of `(S, R^∨)` split as
those of `(S₁, R^∨)` at `z - (k₂ + 1)/2` times those of `(S₂, R^∨)` at `z + (k₁ + 1)/2`. -/
theorem isPairFactorSplitting_spehLeft
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {δ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n' F.Carrier)}
    {k₁ k₂ k' : ℕ}
    {S : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k₁ + k₂ + 1 + 1) * n) F.Carrier)}
    {S₁ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k₁ + 1) * n) F.Carrier)}
    {S₂ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k₂ + 1) * n) F.Carrier)}
    {R : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k' + 1) * n') F.Carrier)}
    (hS : (spehBlockDatum hn δ (k₁ + k₂ + 1)).IsSpeh S)
    (hS₁ : (spehBlockDatum hn δ k₁).IsSpeh S₁) (hS₂ : (spehBlockDatum hn δ k₂).IsSpeh S₂)
    (hR : (spehBlockDatum hn' δ' k').IsSpeh R) :
    IsPairFactorSplitting.{uF, uV} F ψ ν S
      (letI := F.canonicalTopologicalData.topology
       letI := F.canonicalTopologicalData.generalLinearTopologicalGroup ((k' + 1) * n')
       R.contragredient)
      S₁
      (letI := F.canonicalTopologicalData.topology
       letI := F.canonicalTopologicalData.generalLinearTopologicalGroup ((k' + 1) * n')
       R.contragredient)
      S₂
      (letI := F.canonicalTopologicalData.topology
       letI := F.canonicalTopologicalData.generalLinearTopologicalGroup ((k' + 1) * n')
       R.contragredient)
      (spehSplitShift k₁ k₂ 0) (spehSplitShift k₁ k₂ 1) :=
  isPairFactorSplitting_of_isSpeh ψ ν hn hn' hS hS₁ hS₂ hR hR hR fun g => by
    have h := prod_spehRows_split k₁ k₂
      (fun w => ∏ j : Fin (k' + 1), g (w - ((spehBlockDatum hn' δ' k').exponent j : ℂ)))
    simp only [spehBlockDatum_exponent hn δ]
    exact h

/-- MW §I.6.3, printed p. 623, the factors behind `J(δ', a', b') ⊂ δ'[a'] × J(δ', a' + 1, b')`:
for Speh quotients `S` of `(δ, k + 1)` and `R`, `R₁`,
`R₂` of `(δ', k' + 2)`, `(δ', 1)`, `(δ', k' + 1)`, the pair factors of `(S, R^∨)` split as those
of `(S, R₁^∨)` at `z + (k' + 1)/2` times those of `(S, R₂^∨)` at `z - 1/2`. -/
theorem isPairFactorSplitting_spehRight
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {δ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n' F.Carrier)}
    {k k' : ℕ}
    {S : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * n) F.Carrier)}
    {R : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k' + 1 + 1) * n') F.Carrier)}
    {R₁ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((0 + 1) * n') F.Carrier)}
    {R₂ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k' + 1) * n') F.Carrier)}
    (hS : (spehBlockDatum hn δ k).IsSpeh S) (hR : (spehBlockDatum hn' δ' (k' + 1)).IsSpeh R)
    (hR₁ : (spehBlockDatum hn' δ' 0).IsSpeh R₁) (hR₂ : (spehBlockDatum hn' δ' k').IsSpeh R₂) :
    IsPairFactorSplitting.{uF, uV} F ψ ν S
      (letI := F.canonicalTopologicalData.topology
       letI := F.canonicalTopologicalData.generalLinearTopologicalGroup ((k' + 1 + 1) * n')
       R.contragredient)
      S
      (letI := F.canonicalTopologicalData.topology
       letI := F.canonicalTopologicalData.generalLinearTopologicalGroup ((0 + 1) * n')
       R₁.contragredient)
      S
      (letI := F.canonicalTopologicalData.topology
       letI := F.canonicalTopologicalData.generalLinearTopologicalGroup ((k' + 1) * n')
       R₂.contragredient)
      (-spehSplitShift 0 k' 0) (-spehSplitShift 0 k' 1) :=
  isPairFactorSplitting_of_isSpeh ψ ν hn hn' hS hS hS hR hR₁ hR₂ fun g => by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h := prod_spehColumns_split k' ((spehBlockDatum hn δ k).exponent i : ℂ) g
    simp only [spehBlockDatum_exponent hn' δ']
    exact h

end SpehSplits

end Langlands.NormalizedIntertwining
