import Langlands.BaseChange.CyclicRankOneSegmentHead
import Langlands.Correspondence.RankOneExistence
import Langlands.JacquetLanglands.TransferInputs.SteinbergEllipticCharacterProof
import Langlands.JacquetLanglands.TransferInputs.UnitaryDivisionReduction
import Langlands.LocalField.PadicResidueNormalization

/-! # The centered Steinberg segment in the rectangular parameter model -/

noncomputable section

namespace Langlands.BaseChange.CyclicCenteredSteinberg

open GeneralLinear ValuativeRel MeasureTheory HarmonicAnalysis Classification JacquetLanglands
open Unramified Correspondence
open CyclicRankOneSegmentHead (segment shiftedParameter)
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality residueCardinality_pos)
open Conductor.OrderedUnramifiedProductComparison (data_ord)
open scoped NNReal

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

private local instance (n : ℕ) : TotallyDisconnectedSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier n

private local instance (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  (T).generalLinearLocallyCompactSpace n

private abbrev trivialLine : SupercuspidalRep.{u, max u v} (F := F.Carrier) (n := 1) :=
  rankOneSupercuspidalObject F (Unramified.character F 1)

private abbrev trivialCuspidal : (T).CuspidalDatum.{max u v, u} :=
  ⟨1, Nat.one_pos, (trivialLine F).isoClass⟩

private abbrev centeredSegment (d : ℕ) :=
  tadicCenteredSegment (trivialCuspidal F) (d + 1) (Nat.succ_pos d) 0

private abbrev midpoint (d : ℕ) : ℝ := (((d + 1 : ℕ) : ℝ) - 1) / 2

/-- The initial member of the centered segment on the trivial cuspidal line. -/
abbrev centeredInitial (d : ℕ) : SupercuspidalRep.{u, max u v} (F := F.Carrier) (n := 1) :=
  (trivialLine F).twist ((T).determinantPowerCharacter 1 (-midpoint d))
    ((T).isOpen_ker_determinantPowerCharacter 1 (-midpoint d))
    ((T).ker_determinant_le_ker_determinantPowerCharacter 1 (-midpoint d))

/-- The actual head of the centered segment, with the classification's rank expression. -/
def centeredHead (d : ℕ) : SmoothRep.{0, u, max u v} ℂ (GeneralLinear ((d + 1) * 1) F.Carrier) :=
  tadicSegmentHead (trivialCuspidal F) (Nat.succ_pos d)

private theorem centeredInitial_represents (d : ℕ) :
    (centeredSegment.{u, v} F d).base.IsRepresentedBy (centeredInitial.{u, v} F d) := by
  change (centeredInitial.{u, v} F d).isoClass = (T).supercuspidalClassRealPowerTwist 1
    (0 - ((↑(d + 1) : ℝ) - 1) / 2) (trivialLine.{u, v} F).isoClass
  rw [zero_sub]
  rfl

/-- The centered head belongs to the segment of the displayed initial character. -/
theorem centeredHead_isSegmentHead (d : ℕ) :
    (T).IsSegmentHead (segment F (centeredInitial.{u, v} F d) d) (centeredHead.{u, v} F d) := by
  let Δ := centeredSegment.{u, v} F d
  let A := centeredInitial.{u, v} F d
  let J := centeredHead.{u, v} F d
  exact (((T).isSegmentHead_iff (segment F A d) J A rfl).mpr
    (((T).isSegmentHead_iff Δ J A (centeredInitial_represents F d)).mp
      (isSegmentHead_tadicSegmentHead (trivialCuspidal F) (Nat.succ_pos d))))

private theorem trivialLine_apply (g : GeneralLinear 1 F.Carrier) (x : (trivialLine.{u, v} F).obj) :
    (trivialLine F).obj.representation g x = x := by
  change (Unramified.character F (1 : ℂˣ) (determinant g) : ℂ) • x = x
  simp only [Unramified.character_apply, one_zpow, Units.val_one, one_smul]

/-- The initial character is a line over the independent coefficient universe. -/
def centeredInitialLine (d : ℕ) : (centeredInitial.{u, v} F d).obj ≃ₗ[ℂ] ℂ :=
  ULift.moduleEquiv

/-- The uniformizer value of the centered segment's initial character. -/
def centeredInitialParameter (d : ℕ) : ℂˣ := shiftedParameter F 1 (-midpoint d)

variable {ϖ : F.Carrierˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F.Carrier) q)

/-- The centered initial block acts by the scalar character attached to its
uniformizer value. -/
theorem centeredInitial_scalar (d : ℕ) (g : GeneralLinear 1 F.Carrier)
    (x : (centeredInitial.{u, v} F d).obj) :
    (centeredInitial F d).obj.representation g x =
      (Conductor.UnramifiedPrincipalSeries.character hϖ (centeredInitialParameter F d) (determinant g) : ℂ) • x := by
  change ((T).determinantPowerCharacter 1 (-midpoint d) g : ℂ) •
    (trivialLine F).obj.representation g x = _
  have htr := trivialLine_apply F g x
  rw [htr]
  have he := DFunLike.congr_fun ((T).realPowerDeterminant_eq_unramifiedCharacter 1 (-midpoint d)) g
  change (T).determinantPowerCharacter 1 (-midpoint d) g =
    realPowerCharacter (T).normalizedAbsUnits (-midpoint d) (T).uniformizerUnit ^ (T).ord (determinant g) at he
  rw [he, centeredInitialParameter, shiftedParameter, mul_one,
    Conductor.UnramifiedPrincipalSeries.character_apply]
  exact congrArg (fun k : ℤ =>
    (((realPowerCharacter (T).normalizedAbsUnits (-midpoint d) (T).uniformizerUnit ^ k : ℂˣ) : ℂ) • x))
    (data_ord hϖ (determinant g))

/-- The common positive scale in the decreasing centered rectangular tuple. -/
def centeredScale (q d : ℕ) : ℝ := (q : ℝ) ^ (-midpoint d)

include hq in
/-- The scale used in the centered row is positive. -/
theorem centeredScale_pos (d : ℕ) : 0 < centeredScale q d :=
  Real.rpow_pos_of_pos (by exact_mod_cast residueCardinality_pos hq) _

include hq in
/-- The initial parameter of the increasing segment is the last parameter of the
centered decreasing row. -/
theorem centeredInitialParameter_val (d : ℕ) :
    (centeredInitialParameter F d : ℂ) = (centeredScale q d : ℂ) * (q : ℂ) ^ d := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast residueCardinality_pos hq
  have hcard : (T).residueCardinality = q := ((T).general_residueCardinality_eq).symm.trans hq.symm
  have hval : (((T).normalizedAbsUnits (T).uniformizerUnit : ℝ≥0) : ℝ) = (q : ℝ)⁻¹ := by
    change (T).normalizedAbs (T).uniformizer = (q : ℝ)⁻¹
    rw [(T).normalizedAbs_uniformizer, hcard, zpow_neg_one]
  rw [centeredInitialParameter, shiftedParameter, mul_one, coe_realPowerCharacter, hval,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [Real.inv_rpow hq0.le, ← Real.rpow_neg hq0.le, neg_neg, centeredScale,
    ← Real.rpow_natCast (q : ℝ) d, ← Real.rpow_add hq0]
  congr 1
  simp only [midpoint, Nat.cast_add, Nat.cast_one]
  ring

set_option backward.isDefEq.respectTransparency false in
private theorem trivialCuspidal_isUnitary : (trivialCuspidal.{u, v} F).IsUnitary := by
  let τ := Representation.trivial ℂ (GeneralLinear 1 F.Carrier) ℂ
  let A := trivialLine.{u, v} F
  let E : τ.Equiv A.obj.representation :=
    Representation.Equiv.mk ULift.moduleEquiv.symm (fun g => by
      apply LinearMap.ext
      intro x
      change ULift.moduleEquiv.symm x = A.obj.representation g (ULift.moduleEquiv.symm x)
      rw [trivialLine_apply])
  have hsq := (isSquareIntegrable_iff_of_equiv E).mp (isSquareIntegrable_trivial_one F.Carrier)
  exact glSquareIntegrableUnitarity p F T 1 Nat.one_pos A.obj A.obj.representation A.property.1 hsq

/-- The centered head is irreducible and square-integrable. -/
theorem centeredHead_properties (d : ℕ) :
    (centeredHead.{u, v} F d).representation.IsIrreducible ∧
      IsSquareIntegrable (centeredHead.{u, v} F d).representation := by
  have h := tadicSpehDatum_isDiscreteSeries.{u, v} (trivialCuspidal F) (Nat.succ_pos d)
    (trivialCuspidal_isUnitary F) 1 Nat.one_pos
  exact ⟨h.1, h.2.2⟩

set_option backward.isDefEq.respectTransparency false in
private theorem centeredSocle_trivial (d : ℕ)
    (g : GeneralLinear ((d + 1) * 1) F.Carrier)
    (x : Aubert.segmentSocleObject.{u, v} F T (centeredSegment F d)) :
    (Aubert.segmentSocleObject.{u, v} F T (centeredSegment F d)).representation g x = x := by
  let Δ := centeredSegment.{u, v} F d
  let P := Aubert.segmentSocleObject.{u, v} F T Δ
  let A := centeredInitial.{u, v} F d
  let χ := realPowerCharacter (T).normalizedAbsUnits (-midpoint d)
  have hAχ : HasScalarCharacter A.obj.representation (MonoidHom.id _) (χ.comp determinant) := by
    intro g x
    have htr := trivialLine_apply F g x
    change (χ (determinant g) : ℂ) • (trivialLine F).obj.representation g x = _
    rw [htr]
    rfl
  obtain ⟨A', hA', hPirr, j, hj, _⟩ := Aubert.segmentSocleObject_spec.{u, v} F T Δ
  have hP := segmentRankOneZelevinskyCharacter.{u, max u v} F T
    Δ χ A rfl (centeredInitial_represents F d) hAχ P ⟨A', hA', hPirr, j, hj⟩
  have hcancel : (T).determinantPowerCharacter ((d + 1) * 1) (midpoint d) *
      χ.comp (determinant : GeneralLinear ((d + 1) * 1) F.Carrier →* F.Carrierˣ) = 1 := by
    change realPowerCharacter ((T).determinantNorm ((d + 1) * 1)) (midpoint d) *
      realPowerCharacter ((T).determinantNorm ((d + 1) * 1)) (-midpoint d) = 1
    rw [← realPowerCharacter_add, add_neg_cancel, realPowerCharacter_zero]
  have he := hP g x
  change P.representation g x = (((T).determinantPowerCharacter ((d + 1) * 1) (midpoint d) *
    χ.comp (determinant : GeneralLinear ((d + 1) * 1) F.Carrier →* F.Carrierˣ)) g : ℂ) • x at he
  simpa only [hcancel, MonoidHom.one_apply, Units.val_one, one_smul] using he

private theorem nonempty_trivialEquiv {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hirr : ρ.IsIrreducible) (htriv : ∀ g x, ρ g x = x) :
    Nonempty (ρ.Equiv (Representation.trivial ℂ G ℂ)) := by
  let := hirr
  let := CharacterSeparation.nontrivial_of_isIrreducible hirr
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let τ := Representation.trivial ℂ G ℂ
  let := τ.isIrreducible_of_complex_finrank_eq_one (Module.finrank_self ℂ)
  let f : τ.IntertwiningMap ρ :=
    { toLinearMap := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v
      isIntertwining' g := by
        apply LinearMap.ext
        intro a
        exact (htriv g (a • v)).symm }
  have hf : f ≠ 0 := by
    intro h
    apply hv
    have he := DFunLike.congr_fun h (1 : ℂ)
    change (1 : ℂ) • v = 0 at he
    simpa only [one_smul] using he
  exact ⟨(f.ofBijective ⟨(Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf,
    (Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right hf⟩).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual centered head has the Steinberg sign on regular elliptic elements. -/
theorem centeredHead_ellipticCharacter (d : ℕ) (g : GeneralLinear ((d + 1) * 1) F.Carrier)
    (hg : IsRegularElliptic g) :
    HasCharacterValue (centeredHead.{u, v} F d).representation
      (centeredHead_properties F d).2.isAdmissible g ((-1 : ℂ) ^ d) := by
  let := LocalFieldTopology.generalLinear_secondCountableTopology F.Carrier ((d + 1) * 1)
  let _ : MeasurableSpace (GeneralLinear ((d + 1) * 1) F.Carrier) := borel _
  let _ : BorelSpace (GeneralLinear ((d + 1) * 1) F.Carrier) := ⟨rfl⟩
  intro μ _
  let Δ := centeredSegment.{u, v} F d
  let J := centeredHead.{u, v} F d
  let P := Aubert.segmentSocleObject.{u, v} F T Δ
  let hJfin : J.HasFiniteLength :=
    SmoothRep.hasFiniteLength_of_isIrreducible (centeredHead_properties F d).1
  let hPfin : P.HasFiniteLength := Aubert.segmentSocleObject_hasFiniteLength.{u, v} F T Δ
  let adm := glFiniteLengthAdmissibility.{u, max u v} F T ((d + 1) * 1)
  have hK := Aubert.alternatingOperator_segmentSocleClass.{u, v} F T Δ
  have hdeg : Δ.degree - Δ.length = 0 := by
    change (d + 1) * 1 - (d + 1) = 0
    simp
  rw [hdeg, pow_zero, one_smul, Aubert.segmentSpecialClass_of_object F T Δ J hJfin
    (isSegmentHead_tadicSegmentHead (trivialCuspidal F) (Nat.succ_pos d))] at hK
  have hK' : Aubert.alternatingOperator.{u, v} F T ((d + 1) * 1)
      (Aubert.segmentSocleClass.{u, v} F T Δ) =
        SmoothRep.FiniteLengthGrothendieckGroup.ofRepresentation J hJfin := hK
  obtain ⟨_, _, hPirr, _, _, _⟩ := Aubert.segmentSocleObject_spec.{u, v} F T Δ
  have hp : HasLocalValue μ (Character.exactK0DistributionCharacter μ adm
      (Aubert.segmentSocleClass.{u, v} F T Δ)) g 1 := by
    change HasLocalValue μ (Character.exactK0DistributionCharacter μ adm
      (SmoothRep.FiniteLengthGrothendieckGroup.ofRepresentation P hPfin)) g 1
    rw [Character.exactK0DistributionCharacter_ofRepresentation μ adm P hPfin]
    obtain ⟨E⟩ := nonempty_trivialEquiv P.representation hPirr (centeredSocle_trivial F d)
    exact hasCharacterValue_one_of_equiv_trivial P.representation (adm P hPfin) E g μ
  have hv := localValue_alternatingOperator.{u, v} F T
    (n := (d + 1) * 1) (Nat.mul_pos (Nat.succ_pos d) Nat.one_pos) μ _ g 1 hg hp
  rw [hK', Character.exactK0DistributionCharacter_ofRepresentation μ adm J hJfin] at hv
  simpa only [Nat.mul_one, Nat.add_sub_cancel, mul_one] using hv

/-- The centered Steinberg representation on the actual row rank. -/
abbrev steinberg (d : ℕ) : SmoothRep.{0, u, max u v} ℂ (GeneralLinear (d + 1) F.Carrier) :=
  (Derivative.generalLinearRankCast T (Nat.mul_one (d + 1))).obj (centeredHead.{u, v} F d)

private theorem cast_properties {a b : ℕ} (h : a = b)
    (J : SmoothRep.{0, u, max u v} ℂ (GeneralLinear a F.Carrier))
    (hJ : J.representation.IsIrreducible ∧ IsSquareIntegrable J.representation) :
    let J' := (Derivative.generalLinearRankCast T h).obj J
    J'.representation.IsIrreducible ∧ IsSquareIntegrable J'.representation := by
  subst b
  exact hJ

theorem steinberg_properties (d : ℕ) :
    (steinberg.{u, v} F d).representation.IsIrreducible ∧
      IsSquareIntegrable (steinberg.{u, v} F d).representation :=
  cast_properties F _ _ (centeredHead_properties F d)

private theorem cast_ellipticCharacter {a b : ℕ} (h : a = b)
    (J : SmoothRep.{0, u, max u v} ℂ (GeneralLinear a F.Carrier))
    (hJ : IsAdmissible J.representation) (c : ℂ)
    (hchar : ∀ g, IsRegularElliptic g → HasCharacterValue J.representation hJ g c) :
    let J' := (Derivative.generalLinearRankCast T h).obj J
    ∀ (hJ' : IsAdmissible J'.representation) g,
      IsRegularElliptic g → HasCharacterValue J'.representation hJ' g c := by
  subst b
  intro J' hJ' g hg
  exact hchar g hg

theorem steinberg_ellipticCharacter (d : ℕ) (g : GeneralLinear (d + 1) F.Carrier)
    (hg : IsRegularElliptic g) :
    HasCharacterValue (steinberg.{u, v} F d).representation
      (steinberg_properties F d).2.isAdmissible g ((-1 : ℂ) ^ d) :=
  cast_ellipticCharacter F _ _ _ _ (centeredHead_ellipticCharacter F d) _ g hg

end Langlands.BaseChange.CyclicCenteredSteinberg

namespace Langlands.BaseChange

open GeneralLinear ValuativeRel JacquetLanglands Unramified
open CyclicCenteredSteinberg CyclicRankOneSegmentHead
open Conductor.UnramifiedPrincipalSeries (character IsResidueCardinality)

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private local instance (n : ℕ) : TotallyDisconnectedSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier n

private local instance (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n

/-- The centered rank-one head has the initial parameter of the rectangular
model and gives an irreducible square-integrable Steinberg representation
with the regular elliptic sign at the actual row rank. -/
def CyclicCenteredSteinbergStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (d : ℕ)
    {ϖ : F.Carrierˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier) ϖ)
    {q : ℕ} (_hq : IsResidueCardinality (F := F.Carrier) q),
    (∀ g x, (centeredInitial.{u, v} F d).obj.representation g x =
      (character hϖ (centeredInitialParameter F d) (determinant g) : ℂ) • x) ∧
    (centeredInitialParameter F d : ℂ) = (centeredScale q d : ℂ) * (q : ℂ) ^ d ∧
    F.canonicalTopologicalData.IsSegmentHead
      (segment F (centeredInitial.{u, v} F d) d) (centeredHead.{u, v} F d) ∧
    ∃ hSt : F.canonicalTopologicalData.IsSquareIntegrable (steinberg.{u, v} F d).representation,
      (steinberg.{u, v} F d).representation.IsIrreducible ∧
      ∀ g, IsRegularElliptic g →
        HasCharacterValue (steinberg.{u, v} F d).representation hSt.isAdmissible g ((-1 : ℂ) ^ d)

set_option backward.isDefEq.respectTransparency false in
theorem cyclicCenteredSteinberg : CyclicCenteredSteinbergStatement.{u, v} := by
  intro p hp F d ϖ hϖ q hq
  exact ⟨centeredInitial_scalar F hϖ d, centeredInitialParameter_val F hq d,
    centeredHead_isSegmentHead F d, (steinberg_properties F d).2, (steinberg_properties F d).1,
    steinberg_ellipticCharacter F d⟩

end Langlands.BaseChange
