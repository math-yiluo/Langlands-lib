import Langlands.BaseChange.PadicSquareIntegrableNotInduced
import Langlands.Representation.Classification.SpehHermitian
import Langlands.Representation.Classification.SpehLanglandsAdapters
import Langlands.Representation.Classification.TwistedProductOrdinaryDualProof
import Langlands.Representation.CuspidalSupport.CuspidalEmbeddingProof
import Langlands.Representation.Intertwining.ComaximalRestriction
import Langlands.Representation.NormalizedIntertwining.SpehBlockImage
import Langlands.Representation.Smooth.Contragredient.ExactProof

/-! The centered quotient data for Speh blocks and their smooth duals. -/

noncomputable section

namespace Langlands.Classification.SpehDatum

open GeneralLinear PadicField.TopologicalData

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- The centered segment with the same length and the contragredient
square-integrable block. -/
def dual (d : SpehDatum.{uF, uV} F T) : SpehDatum.{uF, uV} F T :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup d.rank
  { rank := d.rank
    rank_pos := d.rank_pos
    length := d.length
    length_pos := d.length_pos
    delta := d.delta.contragredient }

theorem dual_isDiscreteSeries (d : SpehDatum.{uF, uV} F T) (hd : d.IsDiscreteSeries) :
    d.dual.IsDiscreteSeries := by
  let := T.topology
  let := T.generalLinearTopologicalGroup d.rank
  change d.delta.contragredient.IsIrreducible ∧
    IsUnitarizable d.delta.contragredient.representation ∧
    T.IsSquareIntegrable d.delta.contragredient.representation
  obtain ⟨hirr, hunit, hsq⟩ := hd
  have hcof := compactOpen_cofinal F T d.rank
  exact ⟨(d.delta.isIrreducible_contragredient_iff hcof hsq.isAdmissible).mpr hirr,
    HarishChandraSchwartz.isUnitarizable_smoothContragredient_of_admissible
      hcof hsq.isAdmissible hunit,
    T.isSquareIntegrable_smoothContragredient d.delta.representation hsq⟩

/-- The centered standard module also has square-integrable quotient data,
whose blocks are the actual twists by the decreasing exponents. -/
def squareIntegrableLanglandsDatum (d : SpehDatum.{uF, uV} F T) (hd : d.IsDiscreteSeries) :
    T.SquareIntegrableLanglandsDatum.{max uF uV, uF} d.degree := by
  let := T.topology
  let D := d.temperedLanglandsDatum hd
  let ν := T.determinantNorm d.rank
  let hform : InvariantPositiveForm d.delta.representation := Classical.choice hd.2.1
  let E : UnitaryExponentData ν d.delta.representation :=
    ⟨0, by rwa [neg_zero, realPowerTwist_zero]⟩
  refine
    { shape := D.shape
      blocks := T.twistedBlocks D.shape D.blocks D.exponent
      irreducible := fun i =>
        (isIrreducible_twist_iff (T.determinantPowerCharacter d.rank (d.exponent i)) _).mpr hd.1
      essentiallySquareIntegrable := fun i =>
        hd.2.2.isEssentiallySquareIntegrable.realPowerTwist (d.exponent i)
      unitaryExponent := fun i => E.shift (d.exponent i)
      antitone := ?_ }
  intro i j hij
  change 0 + d.exponent j ≤ 0 + d.exponent i
  simpa only [zero_add] using d.exponent_strictAnti.antitone hij

theorem squareIntegrableLanglandsDatum_induced (d : SpehDatum.{uF, uV} F T)
    (hd : d.IsDiscreteSeries) :
    (d.squareIntegrableLanglandsDatum hd).induced = d.centeredInduced :=
  rfl

open CategoryTheory HarmonicAnalysis NormalizedIntertwining

private abbrev ascendingInduced (d : SpehDatum.{uF, uV} F T) :
    letI := T.topology
    SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier) :=
  T.twistedProductInduced (BlockShape.uniform d.length d.rank d.rank_pos)
    (fun _ => d.delta) (fun i => -d.exponent i)

private theorem reversedInduced_eq_ascending (d : SpehDatum.{uF, uV} F T) :
    let B := BlockShape.uniform d.length d.rank d.rank_pos
    induced T (permutedShape B Fin.revPerm) (permutedBlocks Fin.revPerm (fun _ => d.delta))
      (permutedParameter Fin.revPerm (fun i => (d.exponent i : ℂ))) = d.ascendingInduced := by
  let B := BlockShape.uniform d.length d.rank d.rank_pos
  let s : Fin B.length → ℝ := fun i => -d.exponent i
  have hparam : (fun i : Fin B.length => (d.exponent i.rev : ℂ)) =
      fun i => (s i : ℂ) :=
    funext fun i => congrArg Complex.ofReal (SpehDatum.exponent_rev F T d i)
  exact (congrArg (induced T B (fun _ => d.delta)) hparam).trans
    (twistedProductInduced_eq_induced_real T B (fun _ => d.delta) s).symm

private theorem exists_ascendingEmbedding
    (d : SpehDatum.{uF, uV} F F.canonicalTopologicalData)
    (hL : LanglandsQuotientImageStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (S : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier))
    (hS : d.IsSpeh S) :
    letI := F.canonicalTopologicalData.topology
    ∃ j : S.representation.IntertwiningMap d.ascendingInduced.representation,
      Function.Injective j := by
  let := F.canonicalTopologicalData.topology
  let B := BlockShape.uniform d.length d.rank d.rank_pos
  let J := induced F.canonicalTopologicalData (permutedShape B Fin.revPerm)
    (permutedBlocks Fin.revPerm (fun _ => d.delta))
    (permutedParameter Fin.revPerm (fun i => (d.exponent i : ℂ)))
  let P (X : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier)) :=
    ∃ j : S.representation.IntertwiningMap X.representation, Function.Injective j
  obtain ⟨A, _, ⟨e⟩⟩ := exists_normalizedValue_range_equiv_speh hL ψ ν d S hS
  let inc := Intertwining.subtypeIntertwiner A.range
  have hJ : P J := ⟨inc.comp e.symm.toIntertwiningMap,
    Subtype.val_injective.comp e.symm.injective⟩
  have hEq : J = d.ascendingInduced := d.reversedInduced_eq_ascending
  exact Eq.mp (congrArg P hEq) hJ

private theorem dual_ascendingInduced_equiv (d : SpehDatum.{uF, uV} F T)
    (hd : d.IsDiscreteSeries) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup d.degree
    Nonempty (d.ascendingInduced.contragredient.representation.Equiv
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

/-- The smooth dual of the Speh quotient is a quotient of the centered
standard module built from the smooth dual discrete-series block. -/
theorem dual_isIrreducibleQuotient
    (d : SpehDatum.{uF, uV} F F.canonicalTopologicalData)
    (hL : LanglandsQuotientImageStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (S : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier))
    (hS : d.IsSpeh S) :
    letI := F.canonicalTopologicalData.topology
    letI := F.canonicalTopologicalData.generalLinearTopologicalGroup d.degree
    IsIrreducibleQuotient d.dual.centeredInduced.representation S.contragredient.representation := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.generalLinearTopologicalGroup d.degree
  have hcof := compactOpen_cofinal F T d.degree
  have hSadm := (CuspidalSupport.cuspidalEmbedding F T d.degree S hS.2.1.1).1
  obtain ⟨j, hj⟩ := d.exists_ascendingEmbedding hL ψ ν S hS
  obtain ⟨E⟩ := d.dual_ascendingInduced_equiv hS.1
  have hq := contragredientMap_surjective_of_injective_of_compact_cofinal hcof
    S.isSmooth d.ascendingInduced.isSmooth j hj
  exact ⟨(S.isIrreducible_contragredient_iff hcof hSadm).mpr hS.2.1.1,
    (contragredientMap j).comp E.symm.toIntertwiningMap, hq.comp E.symm.surjective⟩

end Langlands.Classification.SpehDatum
