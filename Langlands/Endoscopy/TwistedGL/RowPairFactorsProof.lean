import Langlands.Endoscopy.TwistedGL.RowPairFactorsStatement
import Langlands.Endoscopy.TwistedGL.LanglandsProjectionProof
import Langlands.Representation.NormalizedIntertwining.SpehBlockQuotientData
import Langlands.Representation.NormalizedIntertwining.SpehBlockPairFactors
import Langlands.Representation.NormalizedIntertwining.TemperedNormalizingFactors
import Langlands.Representation.NormalizedIntertwining.QuotientImageDatum

/-! # Shifted pair factors for the row quotients of a GL standard module -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining
  Classification RankinSelberg PadicField.TopologicalData _root_.Polynomial

universe uF uV

section Rows

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

set_option maxHeartbeats 800000 in
/-- The smooth dual of an irreducible quotient of a strictly decreasing row of
tempered blocks is a quotient of the reversed row of the dual blocks, with the
negated exponents (which again decrease). -/
theorem isIrreducibleQuotient_contragredient_reversed
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (hn : 0 < n) (D : BlockShape n)
    (ρ : Blocks.{uF, max uF uV} F.canonicalTopologicalData D) (u : Fin D.length → ℝ)
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (ρ i).representation)
    (hu : StrictAnti u)
    (P : RationalFamily ρ (permutedBlocks Fin.revPerm ρ) id (permutedParameter Fin.revPerm))
    (hP : IsNormalizedPresentation F ψ ν Fin.revPerm ρ P)
    (hPu : P.IsRegularAt (fun j => (u j : ℂ)))
    (J : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (hJ : letI := F.canonicalTopologicalData.topology
      IsIrreducibleQuotient (F.canonicalTopologicalData.twistedProductInduced D ρ u).representation
        J.representation) :
    letI := F.canonicalTopologicalData.topology
    letI := F.canonicalTopologicalData.generalLinearTopologicalGroup n
    IsIrreducibleQuotient
      (F.canonicalTopologicalData.twistedProductInduced (permutedShape D Fin.revPerm)
        (contragredientBlock (permutedBlocks Fin.revPerm ρ))
        (fun b => -u (Fin.revPerm⁻¹ b))).representation
      J.contragredient.representation := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  have hcof := compactOpen_cofinal F T n
  obtain ⟨hJirr, q, hq⟩ := hJ
  have hJadm := (CuspidalSupport.cuspidalEmbedding F T n J hJirr).1
  have hhead := blockImage_isIrreducibleHead.{uF, uV} F temperedStandardHead.{uF, uV} ψ ν hn D ρ
    u hρ hu P hP hPu
  obtain ⟨e⟩ := hhead.nonempty_equiv_of_quotient hJirr q hq
  let Y := T.twistedProductInduced (permutedShape D Fin.revPerm) (permutedBlocks Fin.revPerm ρ)
    (fun i => u (Fin.revPerm⁻¹ i))
  let j := (blockImageIncl T D ρ Fin.revPerm u P).comp e.toIntertwiningMap
  have hj : Function.Injective j :=
    (blockImageIncl_injective T D ρ Fin.revPerm u P).comp e.injective
  have hsurj := contragredientMap_surjective_of_injective_of_compact_cofinal hcof
    J.isSmooth Y.isSmooth j hj
  obtain ⟨E⟩ := twistedProductOrdinaryDual.{uF, max uF uV} F T n hn (permutedShape D Fin.revPerm)
    (permutedBlocks Fin.revPerm ρ) (fun i => u (Fin.revPerm⁻¹ i)) (fun b => (hρ _).2.1)
  let X := T.twistedProductInduced (permutedShape D Fin.revPerm)
    (contragredientBlock (permutedBlocks Fin.revPerm ρ)) (fun b => -u (Fin.revPerm⁻¹ b))
  have E' : Representation.Equiv (smoothContragredient Y.representation) X.representation := E
  have hirr : J.contragredient.representation.IsIrreducible :=
    (J.isIrreducible_contragredient_iff hcof hJadm).mpr hJirr
  let f := (contragredientMap j).comp E'.symm.toIntertwiningMap
  have hf : Function.Surjective f := hsurj.comp E'.symm.surjective
  exact ⟨hirr, f, hf⟩

/-- A strictly decreasing row of irreducible tempered blocks as tempered Langlands data. -/
def rowDatum {n : ℕ} (D : BlockShape n)
    (ρ : Blocks.{uF, max uF uV} F.canonicalTopologicalData D) (u : Fin D.length → ℝ)
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (ρ i).representation)
    (hu : StrictAnti u) :
    F.canonicalTopologicalData.TemperedLanglandsDatum.{max uF uV, uF} n where
  shape := D
  blocks := ρ
  irreducible := fun i => (hρ i).1
  tempered := fun i => (hρ i).2.2
  exponent := u
  strictAnti := hu

/-- The reversed row of the dual blocks with the negated exponents, as tempered
Langlands data. -/
def dualRowDatum {n : ℕ} (D : BlockShape n)
    (ρ : Blocks.{uF, max uF uV} F.canonicalTopologicalData D) (u : Fin D.length → ℝ)
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (ρ i).representation)
    (hu : StrictAnti u) :
    F.canonicalTopologicalData.TemperedLanglandsDatum.{max uF uV, uF} n where
  shape := permutedShape D Fin.revPerm
  blocks := contragredientBlock (permutedBlocks Fin.revPerm ρ)
  irreducible := fun b => by
    let T := F.canonicalTopologicalData
    let := T.topology
    let := T.generalLinearTopologicalGroup (D.size (Fin.revPerm⁻¹ b))
    exact ((ρ (Fin.revPerm⁻¹ b)).isIrreducible_contragredient_iff
      (compactOpen_cofinal F T _) (hρ _).2.1).mpr (hρ _).1
  tempered := fun b => (hρ (Fin.revPerm⁻¹ b)).2.2.smoothContragredient
  exponent := fun b => -u (Fin.revPerm⁻¹ b)
  strictAnti := by
    intro b b' hbb'
    have h : Fin.revPerm⁻¹ b' < Fin.revPerm⁻¹ b := by
      change Fin.rev b' < Fin.rev b
      exact Fin.rev_lt_rev.mpr hbb'
    exact neg_lt_neg (hu h)

end Rows

section Factors

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

local instance rowPairFactorsTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

/-- For two irreducible tempered representations, a Langlands pair L-polynomial is
their Rankin–Selberg L-polynomial. -/
theorem isPadicRankLPolynomial_of_tempered {n t : ℕ}
    {π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {σ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)}
    {P : ℂ[X]} (hP : IsBlockPairLPolynomial.{uF, uV} F ψ ν π σ P)
    (hπ : letI := F.canonicalTopologicalData.topology; π.representation.IsIrreducible)
    (hπt : letI := F.canonicalTopologicalData.topology
      F.canonicalTopologicalData.IsTempered π.representation)
    (hσ : letI := F.canonicalTopologicalData.topology; σ.representation.IsIrreducible)
    (hσt : letI := F.canonicalTopologicalData.topology
      F.canonicalTopologicalData.IsTempered σ.representation) :
    IsPadicRankLPolynomial F ψ ν.val π.representation σ.representation P := by
  cases n with
  | zero => exact False.elim hP
  | succ n =>
    cases t with
    | zero => exact False.elim hP
    | succ t =>
      let _ := F.canonicalTopologicalData.topology
      obtain ⟨d, ⟨e⟩⟩ := TemperedStrict.tempered_single_datum.{uF, uV} (Nat.succ_pos n) π hπ hπt
      obtain ⟨d', ⟨e'⟩⟩ := TemperedStrict.tempered_single_datum.{uF, uV} (Nat.succ_pos t) σ hσ hσt
      have h := hP.2.2 d d' ⟨hπ, e.toIntertwiningMap, e.surjective⟩
        ⟨hσ, e'.toIntertwiningMap, e'.surjective⟩
      exact (IsPadicSymmetricLPolynomial.congr_equiv e e').mp h

set_option maxHeartbeats 800000 in
/-- The L-polynomial of two Langlands quotients of tempered data is the product of
the L-polynomials of the pairs of tempered blocks, shifted by the exponents. -/
theorem eval_blockPairLPolynomial_of_temperedData {n t : ℕ}
    {π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {σ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)}
    {L : ℂ[X]} (hL : IsBlockPairLPolynomial.{uF, uV} F ψ ν π σ L)
    (d : F.canonicalTopologicalData.TemperedLanglandsDatum.{max uF uV, uF} n)
    (e : F.canonicalTopologicalData.TemperedLanglandsDatum.{max uF uV, uF} t)
    (hd : d.IsLanglandsQuotient π) (he : e.IsLanglandsQuotient σ)
    (P : Fin d.shape.length → Fin e.shape.length → ℂ[X])
    (hP : ∀ i j, IsBlockPairLPolynomial.{uF, uV} F ψ ν (d.blocks i) (e.blocks j) (P i j))
    (s : ℂ) :
    L.eval (spectralPoint F.canonicalTopologicalData.residueCardinality s) =
      ∏ i, ∏ j, (P i j).eval (spectralPoint F.canonicalTopologicalData.residueCardinality
        (s + (d.exponent i : ℂ) + (e.exponent j : ℂ))) := by
  have hP' (i j) := isPadicRankLPolynomial_of_tempered F ψ ν (hP i j) (d.irreducible i)
    (d.tempered i) (e.irreducible j) (e.tempered j)
  cases n with
  | zero => exact False.elim hL
  | succ n =>
    cases t with
    | zero => exact False.elim hL
    | succ t =>
      change IsLanglandsPairLPolynomial.{uF, uV, uV} F ψ ν.val π σ L at hL
      exact (hL.saturated F ψ ν).eval_eq_prod_realTwists F ψ ν d e hd he P hP' s

/-- A Langlands pair epsilon factor is the block product for every pair of
square-integrable data presenting the two representations. -/
theorem isSquareIntegrableDataEpsilonFactor_of_blockPair {n t : ℕ}
    {π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {σ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)}
    {ε : ℂˣ × ℤ} (hε : IsBlockPairEpsilonFactor.{uF, uV} F ψ ν π σ ε)
    (D : F.canonicalTopologicalData.SquareIntegrableLanglandsDatum.{max uF uV, uF} n)
    (E : F.canonicalTopologicalData.SquareIntegrableLanglandsDatum.{max uF uV, uF} t)
    (hD : D.IsLanglandsQuotient π) (hE : E.IsLanglandsQuotient σ) :
    IsSquareIntegrableDataEpsilonFactor F ψ ν.val D E ε := by
  cases n with
  | zero => exact False.elim hε
  | succ n =>
    cases t with
    | zero => exact False.elim hε
    | succ t =>
      change IsLanglandsPairEpsilonFactor.{uF, uV, uV} F ψ ν.val π σ ε at hε
      exact (hε.saturated F ψ ν).2.2 D E hD hE

/-- The real twist by `a` of the twist by `|det|^0` is the twist by `|det|^(a + 0)`. -/
theorem realPowerTwist_twist_determinantComplexPower_zero {r : ℕ} {W : Type*}
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GeneralLinear r F.Carrier) W) (a : ℝ) :
    realPowerTwist (F.canonicalTopologicalData.determinantNorm r) a
        (twist (F.canonicalTopologicalData.determinantComplexPower r ((0 : ℝ) : ℂ)) ρ) =
      twist (F.canonicalTopologicalData.determinantComplexPower r ((a : ℂ) + ((0 : ℝ) : ℂ))) ρ := by
  rw [realPowerTwist, twist_twist, ← F.canonicalTopologicalData.determinantComplexPower_ofReal,
    ← F.canonicalTopologicalData.determinantComplexPower_add]

/-- Twisting both arguments of a Rankin–Selberg epsilon factor by real powers of
`|det|` translates the spectral variable by the sum of the exponents. -/
theorem exists_isPadicRankEpsilonFactor_twist {r t : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GeneralLinear r F.Carrier) V}
    {ρ' : Representation ℂ (GeneralLinear t F.Carrier) W} {c : ℂˣ × ℤ}
    (hc : IsPadicRankEpsilonFactor F ψ ν.val
      (twist (F.canonicalTopologicalData.determinantComplexPower r ((0 : ℝ) : ℂ)) ρ)
      (twist (F.canonicalTopologicalData.determinantComplexPower t ((0 : ℝ) : ℂ)) ρ') c)
    (a b : ℝ) :
    ∃ c' : ℂˣ × ℤ, IsPadicRankEpsilonFactor F ψ ν.val
      (twist (F.canonicalTopologicalData.determinantComplexPower r ((a : ℂ) + ((0 : ℝ) : ℂ))) ρ)
      (twist (F.canonicalTopologicalData.determinantComplexPower t ((b : ℂ) + ((0 : ℝ) : ℂ))) ρ')
        c' ∧
      ∀ s, epsilonMonomial F.canonicalTopologicalData.residueCardinality c'.1 c'.2 s =
        epsilonMonomial F.canonicalTopologicalData.residueCardinality c.1 c.2
          (s + (a : ℂ) + (b : ℂ)) := by
  obtain ⟨c', hc', hs⟩ := hc.exists_twist_real F ψ ν a b
  rw [realPowerTwist_twist_determinantComplexPower_zero,
    realPowerTwist_twist_determinantComplexPower_zero] at hc'
  exact ⟨c', hc', hs⟩

end Factors

section Refinement

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- Refining each tempered block into unitary square-integrable blocks: the
standard module of tempered data is the induction of the flattened blocks twisted
by the exponents of their rows, and each tempered block is the induction of its
own square-integrable blocks. -/
theorem exists_squareIntegrableRefinement {n : ℕ}
    (d : T.TemperedLanglandsDatum.{max uF uV, uF} n) :
    ∃ (S : BlockRefinement d.shape) (σ : ∀ i, Blocks.{uF, max uF uV} T (S i))
      (_ : ∀ i, QuotientImage.IsUnitarySquareIntegrableBlocks.{uF, uV} T (σ i)),
      letI := T.topology
      Nonempty (d.standardModule.representation.Equiv
        (induced T (d.shape.flatten S) (Parabolic.flattenedSmoothFamily F T d.shape S σ)
          (fun k => (d.exponent ((d.shape.flattenBlockEquiv S).symm k).1 : ℂ) +
            ((0 : ℝ) : ℂ))).representation) ∧
      ∀ i, Nonempty ((d.blocks i).representation.Equiv
        (induced T (S i) (σ i) (fun _ => ((0 : ℝ) : ℂ))).representation) := by
  let := T.topology
  have hex := fun i => temperedBlockExhaustion.{uF, uV} F T (d.shape.size i)
    (d.shape.positive i) (d.blocks i) (d.irreducible i) (d.tempered i)
  choose S σ hσ he using hex
  let e : ∀ i, d.blocks i ≅ T.twistedProductInduced (S i) (σ i) (fun _ => 0) := fun i =>
    (he i).some ≪≫ (T.normalizedProductInductionFunctor (S i)).mapIso
      (Pi.isoMk fun j => (segmentFactorZeroIso T (σ i j)).symm)
  refine ⟨S, σ, fun i k => ⟨(hσ i k).1, (hσ i k).2.1.isAdmissible, (hσ i k).2.2, (hσ i k).2.1⟩,
    ⟨(yEquiv T d.shape d.blocks d.exponent).trans
      (refinementSourceEquiv T d.shape S d.blocks σ (fun _ _ => 0)
        (fun j => (d.exponent j : ℂ)) e)⟩,
    fun i => ⟨(SmoothRep.equivOfIso (e i)).trans (yEquiv T (S i) (σ i) (fun _ => 0))⟩⟩

end Refinement

section Epsilon

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

local instance rowPairEpsilonTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

set_option maxHeartbeats 1600000 in
/-- The epsilon monomial of two Langlands quotients of tempered data is the product
of the epsilon monomials of the pairs of tempered blocks, shifted by the exponents. -/
theorem monomial_blockPairEpsilonFactor_of_temperedData {n t : ℕ}
    {π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {σ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)}
    {ε : ℂˣ × ℤ} (hε : IsBlockPairEpsilonFactor.{uF, uV} F ψ ν π σ ε)
    (d : F.canonicalTopologicalData.TemperedLanglandsDatum.{max uF uV, uF} n)
    (e : F.canonicalTopologicalData.TemperedLanglandsDatum.{max uF uV, uF} t)
    (hd : d.IsLanglandsQuotient π) (he : e.IsLanglandsQuotient σ)
    (b : Fin d.shape.length → Fin e.shape.length → ℂˣ × ℤ)
    (hb : ∀ i j, IsBlockPairEpsilonFactor.{uF, uV} F ψ ν (d.blocks i) (e.blocks j) (b i j))
    (s : ℂ) :
    epsilonMonomial F.canonicalTopologicalData.residueCardinality ε.1 ε.2 s =
      ∏ i, ∏ j, epsilonMonomial F.canonicalTopologicalData.residueCardinality (b i j).1 (b i j).2
        (s + (d.exponent i : ℂ) + (e.exponent j : ℂ)) := by
  let := F.canonicalTopologicalData.topology
  have hq := F.canonicalTopologicalData.residueCardinality_gt_one
  obtain ⟨S, σd, hσd, ⟨Ed⟩, Edi⟩ := exists_squareIntegrableRefinement F.canonicalTopologicalData d
  obtain ⟨S', σe, hσe, ⟨Ee⟩, Eej⟩ := exists_squareIntegrableRefinement F.canonicalTopologicalData e
  have hsd : Antitone fun k => ((d.exponent ((d.shape.flattenBlockEquiv S).symm k).1 : ℂ) +
      ((0 : ℝ) : ℂ)).re := by
    intro k k' hkk'
    have h := d.strictAnti.antitone (d.shape.flattenOuter_mono S hkk')
    simpa [BlockShape.flattenOuter] using h
  have hse : Antitone fun k => ((e.exponent ((e.shape.flattenBlockEquiv S').symm k).1 : ℂ) +
      ((0 : ℝ) : ℂ)).re := by
    intro k k' hkk'
    have h := e.strictAnti.antitone (e.shape.flattenOuter_mono S' hkk')
    simpa [BlockShape.flattenOuter] using h
  have h0 : Antitone fun _ : ℕ => (((0 : ℝ) : ℂ)).re := fun _ _ _ => le_rfl
  let D := QuotientImage.squareIntegrableDatum F.canonicalTopologicalData
    (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData d.shape S σd)
    (fun k => hσd _ _) _ hsd
  let E := QuotientImage.squareIntegrableDatum F.canonicalTopologicalData
    (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData e.shape S' σe)
    (fun k => hσe _ _) _ hse
  let Di (i : Fin d.shape.length) := QuotientImage.squareIntegrableDatum
    F.canonicalTopologicalData (σd i) (hσd i) (fun _ => ((0 : ℝ) : ℂ)) (fun _ _ _ => le_rfl)
  let Ej (j : Fin e.shape.length) := QuotientImage.squareIntegrableDatum
    F.canonicalTopologicalData (σe j) (hσe j) (fun _ => ((0 : ℝ) : ℂ)) (fun _ _ _ => le_rfl)
  obtain ⟨hdirr, qd, hqd⟩ := hd
  obtain ⟨heirr, qe, hqe⟩ := he
  have hD : D.IsLanglandsQuotient π := ⟨hdirr, qd.comp Ed.symm.toIntertwiningMap,
    hqd.comp Ed.symm.surjective⟩
  have hE : E.IsLanglandsQuotient σ := ⟨heirr, qe.comp Ee.symm.toIntertwiningMap,
    hqe.comp Ee.symm.surjective⟩
  have hDi (i) : (Di i).IsLanglandsQuotient (d.blocks i) :=
    ⟨d.irreducible i, (Edi i).some.symm.toIntertwiningMap, (Edi i).some.symm.surjective⟩
  have hEj (j) : (Ej j).IsLanglandsQuotient (e.blocks j) :=
    ⟨e.irreducible j, (Eej j).some.symm.toIntertwiningMap, (Eej j).some.symm.surjective⟩
  have hbij (i j) := isSquareIntegrableDataEpsilonFactor_of_blockPair F ψ ν (hb i j)
    (Di i) (Ej j) (hDi i) (hEj j)
  choose cc hcc hbeq using hbij
  obtain ⟨c, hc, rfl⟩ := isSquareIntegrableDataEpsilonFactor_of_blockPair F ψ ν hε D E hD hE
  let eqd := d.shape.flattenBlockEquiv S
  let eqe := e.shape.flattenBlockEquiv S'
  let g : ((i : Fin d.shape.length) × Fin (S i).length) →
      ((j : Fin e.shape.length) × Fin (S' j).length) → ℂ := fun x y =>
    epsilonMonomial F.canonicalTopologicalData.residueCardinality (cc x.1 y.1 x.2 y.2).1
      (cc x.1 y.1 x.2 y.2).2 (s + (d.exponent x.1 : ℂ) + (e.exponent y.1 : ℂ))
  have key (K L) : epsilonMonomial F.canonicalTopologicalData.residueCardinality (c K L).1
      (c K L).2 s = g (eqd.symm K) (eqe.symm L) := by
    obtain ⟨c', hc', hs⟩ := exists_isPadicRankEpsilonFactor_twist F ψ ν
      (hcc (eqd.symm K).1 (eqe.symm L).1 (eqd.symm K).2 (eqe.symm L).2)
      (d.exponent (eqd.symm K).1) (e.exponent (eqe.symm L).1)
    rw [(hc K L).unique hc']
    exact hs s
  rw [epsilonMonomial_factorProduct c hq s]
  calc ∏ K, ∏ L, epsilonMonomial F.canonicalTopologicalData.residueCardinality (c K L).1
        (c K L).2 s
      = ∏ K, ∏ L, g (eqd.symm K) (eqe.symm L) :=
        Finset.prod_congr rfl fun K _ => Finset.prod_congr rfl fun L _ => key K L
    _ = ∏ x, ∏ y, g x y := by
        rw [← Equiv.prod_comp eqd.symm (fun x => ∏ y, g x y)]
        exact Finset.prod_congr rfl fun K _ => Equiv.prod_comp eqe.symm (g (eqd.symm K))
    _ = ∏ i, ∏ k, ∏ j, ∏ l, g ⟨i, k⟩ ⟨j, l⟩ := by
        rw [Fintype.prod_sigma]
        exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ =>
          Fintype.prod_sigma _
    _ = ∏ i, ∏ j, ∏ k, ∏ l, g ⟨i, k⟩ ⟨j, l⟩ :=
        Finset.prod_congr rfl fun i _ => Finset.prod_comm
    _ = _ := by
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        rw [hbeq i j, epsilonMonomial_factorProduct (cc i j) hq]
        rfl

end Epsilon

section Main

set_option maxHeartbeats 1600000 in
/-- AGIKMS §3.4: for strict real rows of tempered blocks, each pair of irreducible
row quotients has the product L-polynomial and epsilon monomial at the shifted
parameters. -/
theorem rowPairFactors : RowPairFactorsStatement.{uF, uV} := by
  intro p _ F ψ ν n B S δ v J T hT hv hJ
  obtain ⟨Q, hQ⟩ := (rowQuotientFactorization.{uF, uV} F ψ ν B S δ (fun _ => Fin.revPerm) v hT
    (fun g => (hv g).antitone)).1
  have hdual (j : Fin B.length) := isIrreducibleQuotient_contragredient_reversed F ψ ν
    (B.positive j) (S j) (δ j) (v j) (hT j) (hv j) (Q j) (hQ j).1 (hQ j).2 (J j) (hJ j)
  let d (i : Fin B.length) := rowDatum F (S i) (δ i) (v i) (hT i) (hv i)
  let e (j : Fin B.length) := dualRowDatum F (S j) (δ j) (v j) (hT j) (hv j)
  refine ⟨fun i j P Q' hP hQ' z => ?_, fun i j ε b hε hb z => ?_⟩
  · have h := eval_blockPairLPolynomial_of_temperedData F ψ ν hP (d i) (e j) (hJ i) (hdual j)
      (fun a b => Q' a (Fin.revPerm⁻¹ b)) (fun a b => hQ' a (Fin.revPerm⁻¹ b)) z
    rw [h]
    refine Finset.prod_congr rfl fun a _ => ?_
    refine Eq.trans ?_ (Equiv.prod_comp (Fin.revPerm⁻¹ : Equiv.Perm (Fin (S j).length))
      (fun b => (Q' a b).eval (spectralPoint T.residueCardinality
        (z + (v i a : ℂ) - (v j b : ℂ)))))
    refine Finset.prod_congr rfl fun b _ => ?_
    show (Q' a (Fin.revPerm⁻¹ b)).eval (spectralPoint T.residueCardinality
        (z + (v i a : ℂ) + ((-v j (Fin.revPerm⁻¹ b) : ℝ) : ℂ))) =
      (Q' a (Fin.revPerm⁻¹ b)).eval (spectralPoint T.residueCardinality
        (z + (v i a : ℂ) - (v j (Fin.revPerm⁻¹ b) : ℂ)))
    rw [Complex.ofReal_neg, sub_eq_add_neg]
  · have h := monomial_blockPairEpsilonFactor_of_temperedData F ψ ν hε (d i) (e j) (hJ i)
      (hdual j) (fun a d => b a (Fin.revPerm⁻¹ d)) (fun a d => hb a (Fin.revPerm⁻¹ d)) z
    rw [h]
    refine Finset.prod_congr rfl fun a _ => ?_
    refine Eq.trans ?_ (Equiv.prod_comp (Fin.revPerm⁻¹ : Equiv.Perm (Fin (S j).length))
      (fun d => epsilonMonomial T.residueCardinality (b a d).1 (b a d).2
        (z + (v i a : ℂ) - (v j d : ℂ))))
    refine Finset.prod_congr rfl fun d _ => ?_
    show epsilonMonomial T.residueCardinality (b a (Fin.revPerm⁻¹ d)).1
        (b a (Fin.revPerm⁻¹ d)).2 (z + (v i a : ℂ) + ((-v j (Fin.revPerm⁻¹ d) : ℝ) : ℂ)) =
      epsilonMonomial T.residueCardinality (b a (Fin.revPerm⁻¹ d)).1
        (b a (Fin.revPerm⁻¹ d)).2 (z + (v i a : ℂ) - (v j (Fin.revPerm⁻¹ d) : ℂ))
    rw [Complex.ofReal_neg, sub_eq_add_neg]

end Main

end Langlands.Endoscopy.TwistedGL
