import Langlands.BaseChange.Unitary.SimilitudeRegularSphericalOfInputs
import Langlands.BaseChange.Unitary.SimilitudeGroupTopology
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription
import Langlands.BaseChange.Unitary.RegularUnitIntegrability
import Langlands.BaseChange.FundamentalLemma

/-! # Regular spherical descent through proper Levis -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Topology Langlands.HarmonicAnalysis
open Langlands.Shimura.KottwitzLocal Langlands.TraceFormula
open scoped ENNReal NNReal

open private ordinaryFibre twistedFibre similitudeCentralizerId
  from Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
open private SimilitudeModel.centralizerIdEquiv
  from Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n}

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2

private theorem regularStableMatching_of_witnesses
    (hNormalization : SimilitudeRegularFibreNormalization E)
    {f : SchwartzBruhat E.base.G} {φ : SchwartzBruhat E.upper.G}
    (hWitness : ∀ (x : E.base.G) (hx : E.base.IsRegularSemisimple x),
      ∃ (a : SimilitudeRegularFibreChoices E x)
        (o : SimilitudeRegularFibreMeasures E x hx a),
        o.HasIntegrableOrbits f φ ∧ o.ordinarySum f = o.twistedSum φ) :
    RegularStableMatching E f φ := by
  intro x hx
  obtain ⟨a, o, ho, heq⟩ := hWitness x hx
  refine ⟨⟨a.ordinary⟩, ⟨a.twisted⟩, ?_⟩
  intro rF rL μ hμ hF hL
  let b : SimilitudeRegularFibreChoices E x := ⟨rF, rL, μ, hμ, hF, hL⟩
  obtain ⟨o'⟩ := (hNormalization x hx).1 b
  refine ⟨⟨o'.ordinary, o'.twisted, o'.ordinaryTransport, o'.twistedTransport⟩, ?_⟩
  intro oF oL hb
  let ob : SimilitudeRegularFibreMeasures E x hx b :=
    ⟨oF, oL, hb.1, hb.2⟩
  let : a.reference.IsHaarMeasure := a.referenceHaar
  let : b.reference.IsHaarMeasure := b.referenceHaar
  let : LocallyCompactSpace (E.base.centralizer x) :=
    (E.base.isClosed_centralizer x).locallyCompactSpace
  let : SecondCountableTopology (E.base.centralizer x) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  let q := Measure.haarScalarFactor b.reference a.reference
  have hq : 0 < q := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hscale : b.reference = (q : ℝ≥0∞) • a.reference :=
    Measure.isMulLeftInvariant_eq_smul _ _
  obtain ⟨hint, hOrdinary, hTwisted⟩ := (hNormalization x hx).2 a b o ob q hq hscale f φ
  have hsum : ob.ordinarySum f = ob.twistedSum φ := by
    rw [hOrdinary, hTwisted, heq]
  exact ⟨(hint.mp ho).1, (hint.mp ho).2, hsum⟩

section Reindex

variable {G : Type*} [Group G] {θ : G →* G} {X Y : Set G}

private def reindexRepresentatives (hXY : X ⊆ Y) (hYX : Y ⊆ X)
    (a : ConjugacyRepresentatives θ Y) : ConjugacyRepresentatives θ X where
  count := a.count
  rep i := ⟨(a.rep i).val, hYX (a.rep i).property⟩
  covers x := a.covers ⟨x.val, hXY x.property⟩
  distinct := a.distinct

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G}

private def reindexOrbitalMeasures (hXY : X ⊆ Y) (o : RegularOrbitalMeasures θ μ Y) :
    RegularOrbitalMeasures θ μ X where
  centralizer x := o.centralizer ⟨x.val, hXY x.property⟩
  quotient x := o.quotient ⟨x.val, hXY x.property⟩
  haar x := o.haar ⟨x.val, hXY x.property⟩
  rightInvariant x := o.rightInvariant ⟨x.val, hXY x.property⟩
  compatible x := o.compatible ⟨x.val, hXY x.property⟩

end Reindex

private theorem conj_comp_apply {G : Type*} [Group G] (g h t : G) :
    MulAut.conj (g * h) t = MulAut.conj g (MulAut.conj h t) := by
  simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc]

omit [NeZero n] in
private theorem ordinaryFibre_subset {x m : E.base.G} (h : E.base.H)
    (hh : MulAut.conj h (E.base.matrixUnit x) = E.base.matrixUnit m)
    (hν : E.base.multiplier x = E.base.multiplier m) :
    ordinaryFibre E m ⊆ ordinaryFibre E x := by
  intro y hy
  obtain ⟨g, hg⟩ := hy.2
  exact ⟨hν.trans hy.1, g * h, by rw [conj_comp_apply, hh, hg]⟩

private theorem twistedFibre_subset {x m : E.base.G} (h : E.upper.H)
    (hh : MulAut.conj h (E.upper.matrixUnit (E.baseChange x)) =
      E.upper.matrixUnit (E.baseChange m))
    (hν : E.base.multiplier x = E.base.multiplier m) :
    twistedFibre E m ⊆ twistedFibre E x := by
  intro y hy
  obtain ⟨g, hg⟩ := hy.2
  exact ⟨hν.trans hy.1, g * h, by rw [conj_comp_apply, hh, hg]⟩

private theorem rebase_regularWitness {x m : E.base.G}
    (hx : E.base.IsRegularSemisimple x) (hm : E.base.IsRegularSemisimple m)
    (h : E.base.H) (hh : MulAut.conj h (E.base.matrixUnit x) = E.base.matrixUnit m)
    (hν : E.base.multiplier x = E.base.multiplier m)
    {f : SchwartzBruhat E.base.G} {φ : SchwartzBruhat E.upper.G}
    {a : SimilitudeRegularFibreChoices E m} (o : SimilitudeRegularFibreMeasures E m hm a)
    (hint : o.HasIntegrableOrbits f φ) (heq : o.ordinarySum f = o.twistedSum φ) :
    ∃ (b : SimilitudeRegularFibreChoices E x)
      (ob : SimilitudeRegularFibreMeasures E x hx b),
      ob.HasIntegrableOrbits f φ ∧ ob.ordinarySum f = ob.twistedSum φ := by
  have hhL : MulAut.conj (E.ambientExtend h) (E.upper.matrixUnit (E.baseChange x)) =
      E.upper.matrixUnit (E.baseChange m) := by
    simpa only [E.baseChange_matrixUnit, MulAut.conj_apply, map_mul, map_inv] using
      congrArg E.ambientExtend hh
  have hinv : MulAut.conj h⁻¹ (E.base.matrixUnit m) = E.base.matrixUnit x := by
    rw [← hh]
    simp [mul_assoc]
  have hinvL : MulAut.conj (E.ambientExtend h)⁻¹ (E.upper.matrixUnit (E.baseChange m)) =
      E.upper.matrixUnit (E.baseChange x) := by
    rw [← hhL]
    simp [mul_assoc]
  have hOrdinary := ordinaryFibre_subset h⁻¹ hinv hν.symm
  have hTwisted := twistedFibre_subset (E.ambientExtend h)⁻¹ hinvL hν.symm
  let c := E.base.centralizerConj hx h hh hν
  have hc : Measurable (⇑c.symm) := c.symm.continuous.measurable
  let : a.reference.IsHaarMeasure := a.referenceHaar
  let b : SimilitudeRegularFibreChoices E x :=
    { ordinary := reindexRepresentatives hOrdinary (ordinaryFibre_subset h hh hν) a.ordinary
      twisted := reindexRepresentatives hTwisted
        (twistedFibre_subset (E.ambientExtend h) hhL hν) a.twisted
      reference := a.reference.map c.symm
      referenceHaar := c.symm.isHaarMeasure_map _
      ordinaryFrame y :=
        let frame := a.ordinaryFrame ⟨y.val, hOrdinary y.property⟩
        ⟨frame.val * h, by rw [conj_comp_apply, hh, frame.property]⟩
      twistedFrame y :=
        let frame := a.twistedFrame ⟨y.val, hTwisted y.property⟩
        ⟨frame.val * E.ambientExtend h, by rw [conj_comp_apply, hhL, frame.property]⟩ }
  let ob : SimilitudeRegularFibreMeasures E x hx b :=
    { ordinary := reindexOrbitalMeasures hOrdinary o.ordinary
      twisted := reindexOrbitalMeasures hTwisted o.twisted
      ordinaryTransport := fun y => by
        let ym : ordinaryFibre E m := ⟨y.val, hOrdinary y.property⟩
        let em := (E.base.centralizerConj hm (a.ordinaryFrame ym).val
          (a.ordinaryFrame ym).property ym.property.1).trans (similitudeCentralizerId E y.val)
        let ex := (E.base.centralizerConj hx (b.ordinaryFrame y).val
          (b.ordinaryFrame y).property y.property.1).trans (similitudeCentralizerId E y.val)
        have hex : Measurable (⇑ex) := ex.continuous.measurable
        change o.ordinary.centralizer ym = (a.reference.map c.symm).map ex
        rw [o.ordinaryTransport ym, Measure.map_map hex hc]
        change a.reference.map em = _
        congr 1
        funext t
        apply congrArg (similitudeCentralizerId E y.val)
        apply Subtype.ext
        apply E.base.matrixUnit_injective
        change MulAut.conj (a.ordinaryFrame ym).val (E.base.matrixUnit t.val) =
          MulAut.conj ((a.ordinaryFrame ym).val * h) (E.base.matrixUnit (c.symm t).val)
        have ht := E.base.centralizerConj_matrixUnit hx h hh hν (c.symm t)
        change E.base.matrixUnit (c (c.symm t)).val = _ at ht
        rw [c.apply_symm_apply] at ht
        rw [conj_comp_apply, ← ht]
      twistedTransport := fun y => by
        let ym : twistedFibre E m := ⟨y.val, hTwisted y.property⟩
        let em := E.twistedCentralizerConj hm (a.twistedFrame ym).val
          (a.twistedFrame ym).property ym.property.1
        let ex := E.twistedCentralizerConj hx (b.twistedFrame y).val
          (b.twistedFrame y).property y.property.1
        have hex : Measurable (⇑ex) := ex.continuous.measurable
        change o.twisted.centralizer ym = (a.reference.map c.symm).map ex
        rw [o.twistedTransport ym, Measure.map_map hex hc]
        change a.reference.map em = _
        congr 1
        funext t
        apply Subtype.ext
        apply E.upper.matrixUnit_injective
        change MulAut.conj (a.twistedFrame ym).val (E.ambientExtend (E.base.matrixUnit t.val)) =
          MulAut.conj ((a.twistedFrame ym).val * E.ambientExtend h)
            (E.ambientExtend (E.base.matrixUnit (c.symm t).val))
        rw [conj_comp_apply]
        have ht := E.base.centralizerConj_matrixUnit hx h hh hν (c.symm t)
        change E.base.matrixUnit (c (c.symm t)).val = _ at ht
        rw [c.apply_symm_apply] at ht
        rw [ht]
        simp only [MulAut.conj_apply, map_mul, map_inv] }
  exact ⟨b, ob, hint, heq⟩

private theorem regularWitness_of_nonNorm
    (hNormalization : SimilitudeRegularFibreNormalization E)
    (hClasses : UnramifiedSimilitudeRegularClassDescription E)
    (hVanishing : UnramifiedSimilitudeRegularNonNormVanishing E)
    {x : E.base.G} (hx : E.base.IsRegularSemisimple x) (hElliptic : E.base.IsElliptic x)
    (hNotNorm : ¬ ∃ y, E.IsNormOf x y)
    {f : SchwartzBruhat E.base.G} {φ : SchwartzBruhat E.upper.G} (hPair : IsNormPair E f φ) :
    ∃ (a : SimilitudeRegularFibreChoices E x)
      (o : SimilitudeRegularFibreMeasures E x hx a),
      o.HasIntegrableOrbits f φ ∧ o.ordinarySum f = o.twistedSum φ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨rF⟩, ⟨rL⟩⟩ := hClasses x hx
  let : LocallyCompactSpace (E.base.centralizer x) :=
    (E.base.isClosed_centralizer x).locallyCompactSpace
  let a : SimilitudeRegularFibreChoices E x :=
    { ordinary := rF
      twisted := rL
      reference := Measure.haar
      referenceHaar := inferInstance
      ordinaryFrame y := ⟨y.property.2.choose, y.property.2.choose_spec⟩
      twistedFrame y := ⟨y.property.2.choose, y.property.2.choose_spec⟩ }
  obtain ⟨o⟩ := (hNormalization x hx).1 a
  have hZero := ((hVanishing.2 f φ hPair).2 x hx hElliptic hNotNorm).2
    a.ordinary a.reference a.referenceHaar a.ordinaryFrame o.ordinary o.ordinaryTransport
  let : IsEmpty (Fin a.twisted.count) :=
    ⟨fun i => hNotNorm ⟨(a.twisted.rep i).val, (a.twisted.rep i).property⟩⟩
  have hTwisted : o.twistedSum φ = 0 := by
    simp [SimilitudeRegularFibreMeasures.twistedSum, ConjugacyRepresentatives.signedOrbitalIntegral]
  exact ⟨a, o, ⟨hZero.1, fun i => isEmptyElim i⟩, hZero.2.trans hTwisted.symm⟩

/-- The two Levi reductions and product matching give strong induction on the
rank, using the elliptic identities at the base of each descent. -/
theorem similitudeRegularSphericalDescentOfInputs :
    SimilitudeRegularSphericalDescentOfInputs F := by
  classical
  intro hInputs hDescent hElliptic n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn E hField f φ hPair
    obtain ⟨hNormalization, hFibre, hSum, hProduct⟩ := hInputs n E hField
    obtain ⟨hClasses, hCriterion, hVanishing, hOrd, hTw, hCT⟩ := hDescent n E hField
    apply regularStableMatching_of_witnesses hNormalization
    intro x hx
    by_cases hEllipticX : E.base.IsElliptic x
    · by_cases hNorm : E.IsCocentreNorm (E.base.cocentreProjection x)
      · exact hElliptic n E hField f φ hPair x hx hEllipticX
          ((hCriterion x hx hEllipticX).2 hNorm)
      · exact regularWitness_of_nonNorm hNormalization hClasses hVanishing
          hx hEllipticX (fun h => hNorm ((hCriterion x hx hEllipticX).1 h)) hPair
    · obtain ⟨P, m, g, hProper, hg, hMinimal, hCompare⟩ := hFibre hClasses x hx hEllipticX
      have hh : MulAut.conj (E.base.matrixUnit g) (E.base.matrixUnit x) =
          E.base.matrixUnit m.val := by
        simpa only [MulAut.conj_apply, map_mul, map_inv] using congrArg E.base.matrixUnit hg
      have hν : E.base.multiplier x = E.base.multiplier m.val := by
        rw [← hg]
        simp [MulAut.conj_apply, mul_comm, mul_left_comm, mul_assoc]
      have hm : E.base.IsRegularSemisimple m.val := by
        rw [SimilitudeModel.IsRegularSemisimple, ← hh]
        exact E.base.unitary.isRegularSemisimple_conj hx (E.base.matrixUnit g)
      let : LocallyCompactSpace (E.base.centralizer m.val) :=
        (E.base.isClosed_centralizer m.val).locallyCompactSpace
      let μ : Measure (E.base.centralizer m.val) := Measure.haar
      have hμ : μ.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
      obtain ⟨fP, φP, _, _, hPairP, hMeasures⟩ :=
        hSum hOrd hTw hCT P m hm hCompare f φ hPair
      obtain ⟨a, o, rF, rL, oF, oL, eF, eL, _, hF, hL, ho, hoF, hoL, hSumF, hSumL⟩ :=
        hMeasures μ hμ
      have hMatch := hProduct hField fundamentalLemma (fun k _ hk => ih k hk)
        P m hm hProper hMinimal fP φP hPairP a o rF rL oF oL eF eL hF hL hoF hoL
      refine rebase_regularWitness hx hm (E.base.matrixUnit g) hh hν o ho ?_
      rw [hSumF, hSumL, hMatch]

end Langlands.BaseChange.Unitary
