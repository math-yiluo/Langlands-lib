import Langlands.JacquetLanglands.TransferInputs.AubertEllipticCharacter
import Langlands.JacquetLanglands.TransferInputs.SteinbergEllipticCharacter
import Langlands.LocalField.PadicRealization
import Langlands.Representation.Aubert.SegmentGrothendieck
import Langlands.Representation.Classification.RankOneSegmentCharacter
import Langlands.Representation.Classification.TadicSpehHeads
import Langlands.Representation.IrreducibleLine
import Langlands.Representation.Smooth.SmallRealizationProof

/-! # The character of the Steinberg representation on regular elliptic elements -/

noncomputable section

namespace Langlands.JacquetLanglands

open GeneralLinear LocalFieldTopology MeasureTheory HarmonicAnalysis Classification

universe uF uV

private theorem nonempty_trivialLineEquiv {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : ρ.IsIrreducible) (htriv : ∀ g v, ρ g v = v) :
    Nonempty (ℂ ≃ₗ[ℂ] V) := by
  let := CharacterSeparation.nontrivial_of_isIrreducible hρ
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let l : ℂ →ₗ[ℂ] V := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v
  have hsurj : Function.Surjective l := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← span_range_orbit_eq_top hρ hv, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨1, by change (1 : ℂ) • v = ρ x v; rw [one_smul, htriv]⟩
  have hinj : Function.Injective l := LinearMap.ker_eq_bot.mp (by
    rw [Submodule.eq_bot_iff]
    intro c hc
    change c • v = 0 at hc
    exact (smul_eq_zero.mp hc).resolve_right hv)
  exact ⟨LinearEquiv.ofBijective l ⟨hinj, hsurj⟩⟩

private theorem hasCharacterValue_one_of_trivial_action {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : ρ.IsIrreducible) (ha : IsAdmissible ρ) (htriv : ∀ g v, ρ g v = v)
    (g : G) : HasCharacterValue ρ ha g 1 := by
  obtain ⟨e⟩ := nonempty_trivialLineEquiv ρ hρ htriv
  let τ := Representation.trivial ℂ G ℂ
  have hτ : IsAdmissible τ := ⟨BinaryTensor.isSmooth_trivial, fun _ => inferInstance⟩
  have ht := hasCharacterValue_trace τ hτ g
  change HasCharacterValue τ hτ g (LinearMap.trace ℂ ℂ 1) at ht
  exact (hasCharacterValue_iff_of_equivariant τ hτ ρ ha e
    (fun x w => (htriv x (e w)).symm) g 1).mp (by simpa using ht)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)

/-- The Steinberg representation with both its regular elliptic character
and its class as the alternating induction–Jacquet image of a trivial line. -/
def PadicSteinbergAubertWitness (n : ℕ) : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  haveI := T.localField
  haveI := T.generalLinearT2Space n
  haveI := T.generalLinearLocallyCompactSpace n
  haveI := generalLinear_totallyDisconnectedSpace F.Carrier n
  ∃ (St : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (hSt : IsSquareIntegrable St.representation),
    St.representation.IsIrreducible ∧
      (∀ g : GeneralLinear n F.Carrier, IsRegularElliptic g →
        HasCharacterValue St.representation hSt.isAdmissible g ((-1) ^ (n - 1))) ∧
      ∃ (A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
        (hA : A.HasFiniteLength) (hStfin : St.HasFiniteLength),
        (∀ g x, A.representation g x = x) ∧ Module.finrank ℂ A = 1 ∧
        Aubert.alternatingOperator.{uF, uV} F T n
          (SmoothRep.FiniteLengthGrothendieckGroup.ofRepresentation A hA) =
          SmoothRep.FiniteLengthGrothendieckGroup.ofRepresentation St hStfin

private theorem padicSteinbergAubertWitness_mul_one {n : ℕ} (hn : 0 < n) :
    PadicSteinbergAubertWitness.{uF, uV} F T (n * 1) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearT2Space (n * 1)
  let := T.generalLinearLocallyCompactSpace (n * 1)
  let := generalLinear_totallyDisconnectedSpace F.Carrier (n * 1)
  let := generalLinear_secondCountableTopology F.Carrier (n * 1)
  let := T.generalLinearT2Space 1
  let := T.generalLinearLocallyCompactSpace 1
  let := generalLinear_totallyDisconnectedSpace F.Carrier 1
  let τ := Representation.trivial ℂ (GeneralLinear 1 F.Carrier) ℂ
  have hτ := isSquareIntegrable_trivial_one F.Carrier
  let π₀ := SmoothRep.of τ hτ.isAdmissible.1
  let π := SmoothRep.universeLift.{max uF uV} π₀
  let e₀ : τ.Equiv π.representation := SmoothRep.universeLiftEquiv.{max uF uV} π₀
  have hπsq := (isSquareIntegrable_iff_of_equiv e₀).mp hτ
  have hπirr := isIrreducible_of_equiv e₀
    (τ.isIrreducible_of_complex_finrank_eq_one (Module.finrank_self ℂ))
  let A : SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := 1) :=
    ⟨π, hπirr, hπsq.isAdmissible, fun B hB => by
      have hlen : B.length = 1 := by
        have hpos : 0 < B.length := by
          simpa only [BlockShape.toComposition, Composition.length, List.length_ofFn] using
            B.toComposition.length_pos_iff.mpr (by decide : 0 < 1)
        have hle := B.length_le
        omega
      exact (hB (B.singleBlock_parabolic_eq_top hlen F.Carrier)).elim⟩
  let ρ : T.CuspidalDatum.{max uF uV, uF} := ⟨1, by decide, A.isoClass⟩
  have hρ : ρ.IsUnitary := glSquareIntegrableUnitarity p F T 1 (by decide) π π.representation
    hπirr hπsq
  let Δ := tadicCenteredSegment ρ n hn 0
  let s : ℝ := ((n : ℝ) - 1) / 2
  let A₁ := A.twist (T.determinantPowerCharacter 1 (-s))
    (T.isOpen_ker_determinantPowerCharacter 1 (-s))
    (T.ker_determinant_le_ker_determinantPowerCharacter 1 (-s))
  have hA₁ : Δ.base.IsRepresentedBy A₁ := by
    change A₁.isoClass = T.supercuspidalClassRealPowerTwist 1 (0 - s) A.isoClass
    rw [zero_sub]
    rfl
  let χ := realPowerCharacter T.normalizedAbsUnits (-s)
  have hAχ : HasScalarCharacter A₁.obj.representation (MonoidHom.id _)
      (χ.comp determinant) := by
    intro g v
    change (χ (determinant g) : ℂ) • v = _
    rfl
  let P : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n * 1) F.Carrier) :=
    Aubert.segmentSocleObject.{uF, uV} F T Δ
  let hPfin : P.HasFiniteLength :=
    Aubert.segmentSocleObject_hasFiniteLength.{uF, uV} F T Δ
  have hP := Aubert.segmentSocleObject_spec.{uF, uV} F T Δ
  obtain ⟨A', hA', hPirr, j, hj, _⟩ := hP
  have hPscalar := segmentRankOneZelevinskyCharacter.{uF, max uF uV} F T
    Δ χ A₁ rfl hA₁ hAχ P ⟨A', hA', hPirr, j, hj⟩
  have hcancel : T.determinantPowerCharacter (n * 1) s *
      χ.comp (determinant : GeneralLinear (n * 1) F.Carrier →* F.Carrierˣ) = 1 := by
    change realPowerCharacter (T.determinantNorm (n * 1)) s *
      realPowerCharacter (T.determinantNorm (n * 1)) (-s) = 1
    rw [← realPowerCharacter_add, add_neg_cancel, realPowerCharacter_zero]
  change HasScalarCharacter P.representation (MonoidHom.id _) _ at hPscalar
  have hPtriv : ∀ g v, P.representation g v = v := by
    intro g v
    have h := hPscalar g v
    change P.representation g v = ((T.determinantPowerCharacter (n * 1) s *
      χ.comp (determinant : GeneralLinear (n * 1) F.Carrier →* F.Carrierˣ)) g : ℂ) • v at h
    simpa only [hcancel, MonoidHom.one_apply, Units.val_one, one_smul] using h
  let St : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n * 1) F.Carrier) :=
    tadicSegmentHead ρ hn
  have hSt := tadicSpehDatum_isDiscreteSeries.{uF, uV} ρ hn hρ 1 (by decide)
  have hStirr : St.representation.IsIrreducible := hSt.1
  have hStsq : IsSquareIntegrable St.representation := hSt.2.2
  let hStfin : St.HasFiniteLength := SmoothRep.hasFiniteLength_of_isIrreducible hStirr
  have hK := Aubert.alternatingOperator_segmentSocleClass.{uF, uV} F T Δ
  have hdeg : Δ.degree - Δ.length = 0 := by change n * 1 - n = 0; simp
  rw [hdeg, pow_zero, one_smul, Aubert.segmentSpecialClass_of_object F T Δ St hStfin
    (isSegmentHead_tadicSegmentHead ρ hn)] at hK
  have hK' : Aubert.alternatingOperator.{uF, uV} F T (n * 1)
      (Aubert.segmentSocleClass.{uF, uV} F T Δ) =
        SmoothRep.FiniteLengthGrothendieckGroup.ofRepresentation St hStfin := hK
  have hchar (g : GeneralLinear (n * 1) F.Carrier) (hg : IsRegularElliptic g) :
      HasCharacterValue St.representation hStsq.isAdmissible g ((-1) ^ (n * 1 - 1)) := by
    let _ : MeasurableSpace (GeneralLinear (n * 1) F.Carrier) := borel _
    let _ : BorelSpace (GeneralLinear (n * 1) F.Carrier) := ⟨rfl⟩
    intro μ _
    let adm := glFiniteLengthAdmissibility.{uF, max uF uV} F T (n * 1)
    have hp : HasLocalValue μ (Character.exactK0DistributionCharacter μ adm
        (Aubert.segmentSocleClass.{uF, uV} F T Δ)) g 1 := by
      change HasLocalValue μ (Character.exactK0DistributionCharacter μ adm
        (SmoothRep.FiniteLengthGrothendieckGroup.ofRepresentation P hPfin)) g 1
      rw [Character.exactK0DistributionCharacter_ofRepresentation μ adm P hPfin]
      exact hasCharacterValue_one_of_trivial_action P.representation hPirr
        (adm P hPfin) hPtriv g μ
    have h : HasLocalValue μ (Character.exactK0DistributionCharacter μ adm
        (Aubert.alternatingOperator.{uF, uV} F T (n * 1)
          (Aubert.segmentSocleClass.{uF, uV} F T Δ))) g ((-1) ^ (n * 1 - 1) * 1) :=
      localValue_alternatingOperator.{uF, uV} F T
        (n := n * 1) (by simpa only [Nat.mul_one] using hn) μ _ g 1 hg hp
    rw [hK', Character.exactK0DistributionCharacter_ofRepresentation μ adm St hStfin] at h
    simpa only [mul_one] using h
  obtain ⟨e⟩ := nonempty_trivialLineEquiv P.representation hPirr hPtriv
  have hline : Module.finrank ℂ P = 1 := e.finrank_eq.symm.trans (Module.finrank_self ℂ)
  exact ⟨St, hStsq, hStirr, hchar, P, hPfin, hStfin, hPtriv, hline, hK'⟩

/-- The special head of the centered rank-one segment carries the elliptic
character and the Aubert identity on the same representation. -/
theorem padicSteinbergAubertWitness (n : ℕ) (hn : 0 < n) :
    PadicSteinbergAubertWitness.{uF, uV} F T n := by
  simpa only [Nat.mul_one] using padicSteinbergAubertWitness_mul_one.{uF, uV} F T hn

/-- The centered length-`n` segment of the trivial character of `GL₁` has a
square-integrable head with character `(-1)^(n-1)` on the regular elliptic set. -/
theorem steinbergEllipticCharacter : SteinbergEllipticCharacterStatement.{uF, uV} := by
  intro F _ _ _ _ _ n hn
  let L := LocalFieldData.ofInstances F
  let p := ringChar L.ResidueField
  let : Fact p.Prime := ⟨L.residueCharacteristic_prime⟩
  let : CharP L.ResidueField p := ⟨ringChar.spec L.ResidueField⟩
  let K := L.toPadicField p
  let T := L.toPadicTopologicalData p
  obtain ⟨St, hStsq, hStirr, hchar, _⟩ := padicSteinbergAubertWitness.{uF, uV} K T n hn
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearT2Space n
  let := T.generalLinearLocallyCompactSpace n
  let := generalLinear_totallyDisconnectedSpace K.Carrier n
  obtain ⟨St', hSt', ⟨e⟩⟩ := padicIrreducibleSmoothSmallRealization.{uF, max uF uV, uV}
    p K T n St hStirr
  have hSt'sq := (isSquareIntegrable_iff_of_equiv e).mp hStsq
  refine ⟨St', hSt'sq, hSt', fun g hg => ?_⟩
  exact (hasCharacterValue_iff_of_equivariant St.representation hStsq.isAdmissible
    St'.representation hSt'sq.isAdmissible e.toLinearEquiv
    e.toIntertwiningMap.isIntertwining g _).mp (hchar g hg)

end Langlands.JacquetLanglands
