import Langlands.Global.AdelicNormOneDirectionalPairing
import Langlands.Global.AdelicNormOneQuotientIso
import Langlands.Global.AdelicTopEisensteinContinuation
import Langlands.Global.AdelicTemperedVanishingReduction

/-! # Transport of the norm-one pairing to the full standard parabolic -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "Q" => NormOneRationalQuotient F G
local notation "Qtop" => NormOneRationalQuotient F (fam.M fam.top)
local notation "Γ" => rationalNormOneSubgroup F G
local notation "dm" => normOneRationalQuotientHaarMeasure F (fam.M fam.top)
local notation "dg" => normOneRationalQuotientHaarMeasure F G

/-- The compact-times-Levi pairing for the full standard parabolic is integrable
if the norm-one quotient pairing is integrable. At a central translate where the
two functions transform by \(1\) and \(s\), its integral is a positive Haar multiple
of \(\overline{s}\) times the norm-one pairing. -/
def TopPairingTransportStatement : Prop :=
  ∀ (K : Subgroup (AdelicGroupPoints F G))
    (hK : IsCompact (K : Set (AdelicGroupPoints F G))),
    ∃ t : ℝ≥0, 0 < t ∧
      ∀ (f g : S) (x : AdelicGroupPoints F (fam.P fam.top)) (s : ℂ),
        let a := map F (fam.P fam.top) G (fam.p fam.top) x
        let p := normOnePairingSlice (1 : AdelicGroupPoints F G)
        let b (q : Q) := p f q * star (p g q)
        (∀ y, evaluate F G f.val (a * y) = evaluate F G f.val y) →
        (∀ y, evaluate F G g.val (a * y) = s * evaluate F G g.val y) →
        Integrable b dg →
        let I := fam.squareIntegrablePairingIntegrand K fam.top x
          (evaluate F G f.val) (evaluate F G g.val)
        let measure := fam.squareIntegrablePairingMeasure K hK fam.top
        Integrable I measure ∧
          (∫ z, I z ∂measure) = star s * ((t : ℝ) : ℂ) * (∫ q, b q ∂dg)

set_option maxHeartbeats 2200000 in
theorem topPairingTransport : fam.TopPairingTransportStatement := by
  intro K hK
  let ek := compactHaarProbability F G K hK
  let L := fam.l fam.top ≫ fam.p fam.top
  let : IsIso L := fam.isIso_topLevi
  let e := asIso L
  let qIso := normOneQuotientIso e
  obtain ⟨t, ht, hmeasure⟩ := normOneQuotientIsoHaar e
  let kOne (k : K) : normOneSubgroup F G :=
    ⟨k.val, compactSubgroup_le_normOneSubgroup F G K hK k.property⟩
  have hkOne : Continuous kOne := continuous_subtype_val.subtype_mk _
  let translate (k : K) := LeftCosetSpace.rightTranslate Γ (kOne k)
  let project (z : K × Qtop) : Q := translate z.1 (qIso z.2)
  have hproj : Measurable project := by
    let move (z : K × Q) : Q := (MulOpposite.op (kOne z.1)) • z.2
    let lift (z : K × Qtop) : K × Q := (z.1, qIso z.2)
    have hMove : Continuous move :=
      ((MulOpposite.continuous_op.comp hkOne).comp continuous_fst).smul continuous_snd
    have hLift : Measurable lift := measurable_fst.prodMk (qIso.measurable.comp measurable_snd)
    change Measurable (move ∘ lift)
    exact hMove.measurable.comp hLift
  have := normOneHaarRightInvariant F G fam.connectedReductive.smooth fam.connectedReductive.connectedSpace
  have hshift (k : K) : MeasurePreserving (translate k) dg dg :=
    measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure F G (kOne k)
  have hfibre (k : K) : Measure.map (fun q : Qtop => project (k, q)) dm = (t : ℝ≥0∞) • dg := by
    change Measure.map (translate k ∘ qIso) dm = _
    rw [← Measure.map_map (hshift k).measurable qIso.measurable, hmeasure,
      Measure.map_smul _ (hshift k).measurable.aemeasurable, (hshift k).map_eq]
  have hskew := (MeasurePreserving.id ek).skew_product hproj (Filter.Eventually.of_forall hfibre)
  have hSnd : MeasurePreserving (Prod.snd : K × Q → Q)
      (ek.prod ((t : ℝ≥0∞) • dg)) ((t : ℝ≥0∞) • dg) := measurePreserving_snd
  have hpres : MeasurePreserving project (ek.prod dm) ((t : ℝ≥0∞) • dg) :=
    hSnd.comp hskew
  refine ⟨t, ht, ?_⟩
  intro f g x s a p b hf hg hb I measure
  have heq (z : K × Qtop) : I z = star s * b (project z) := by
    have hq : LeftCosetSpace.mk (rationalNormOneSubgroup F (fam.M fam.top)) z.2.out = z.2 :=
      Quotient.out_eq z.2
    have hpt : project z = LeftCosetSpace.mk Γ (normOnePointsIso e z.2.out * kOne z.1) := by
      change LeftCosetSpace.rightTranslate Γ (kOne z.1) (normOneQuotientIso e z.2) = _
      conv_lhs => rw [← hq]
      rw [normOneQuotientIso_mk, LeftCosetSpace.rightTranslate_mk]
    let w : AdelicGroupPoints F G := map F (fam.M fam.top) G L
      (z.2.out : normOneSubgroup F (fam.M fam.top)).val * z.1.val
    have hw : (normOnePointsIso e z.2.out * kOne z.1).val = w := rfl
    have hp (u : S) : p u (project z) = evaluate F G u.val w := by
      rw [hpt]
      change normOnePairingSlice (1 : AdelicGroupPoints F G) u
          (LeftCosetSpace.mk Γ (normOnePointsIso e z.2.out * kOne z.1)) = _
      rw [normOnePairingSlice_mk, mul_one, hw]
    change evaluate F G f.val (a * map F (fam.M fam.top) G L
        (z.2.out : normOneSubgroup F (fam.M fam.top)).val * z.1.val) *
        star (evaluate F G g.val (a * map F (fam.M fam.top) G L
          (z.2.out : normOneSubgroup F (fam.M fam.top)).val * z.1.val)) =
      star s * (p f (project z) * star (p g (project z)))
    simp only [mul_assoc a, ← show w = map F (fam.M fam.top) G L
      (z.2.out : normOneSubgroup F (fam.M fam.top)).val * z.1.val from rfl, hf, hg, hp, star_mul]
    ring
  have hb' : Integrable b ((t : ℝ≥0∞) • dg) := hb.smul_measure_nnreal
  refine ⟨((hpres.integrable_comp_of_integrable hb').const_mul (star s)).congr
    (Filter.Eventually.of_forall (fun z => (heq z).symm)), ?_⟩
  have hbMap : AEStronglyMeasurable b (Measure.map project (ek.prod dm)) :=
    hpres.map_eq.symm ▸ hb'.aestronglyMeasurable
  change (∫ z, I z ∂(ek.prod dm)) = _
  simp_rw [heq]
  rw [integral_const_mul, ← integral_map hpres.measurable.aemeasurable hbMap, hpres.map_eq,
    integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul, mul_assoc]

end Langlands.Global.StandardParabolicFamily
