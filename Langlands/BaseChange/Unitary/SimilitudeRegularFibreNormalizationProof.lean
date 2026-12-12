import Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
import Langlands.BaseChange.Unitary.SimilitudeHaarUnimodular
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Haar
import Langlands.BaseChange.Unitary.SimilitudeSplitOrbital
import Langlands.BaseChange.Unitary.SimilitudeUnimodular
import Langlands.BaseChange.TwistedOrbitalConjugation
import Langlands.TraceFormula.SingleOrbitGeometricTrace

/-! # Quotient measures on regular similitude norm fibres -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Topology Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
open scoped ENNReal NNReal

open private ordinaryFibre twistedFibre similitudeCentralizerId from
  Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
open private exists_orbitalMeasures from Langlands.BaseChange.Unitary.SimilitudeSplitOrbital

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

private local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H := Subtype.borelSpace _

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n}

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (i : E.extension.I) : T2Space (E.extension.B i) :=
  (E.extension.localData i).fieldT2

private abbrev ordinaryFrameEquiv {x : E.base.G} (hx : E.base.IsRegularSemisimple x)
    (a : SimilitudeRegularFibreChoices E x) (y : ordinaryFibre E x) :
    E.base.centralizer x ≃ₜ* twistedCentralizer (MonoidHom.id E.base.G) y.val :=
  (E.base.centralizerConj hx (a.ordinaryFrame y).val (a.ordinaryFrame y).property
    y.property.1).trans (similitudeCentralizerId E y.val)

private abbrev twistedFrameEquiv {x : E.base.G} (hx : E.base.IsRegularSemisimple x)
    (a : SimilitudeRegularFibreChoices E x) (z : twistedFibre E x) :
    E.base.centralizer x ≃ₜ* twistedCentralizer E.action.toMonoidHom z.val :=
  E.twistedCentralizerConj hx (a.twistedFrame z).val (a.twistedFrame z).property z.property.1

omit [NeZero n] in
private theorem ordinaryCentralizer_closed (y : E.base.G) :
    IsClosed (twistedCentralizer (MonoidHom.id E.base.G) y : Set E.base.G) := by
  rw [twistedCentralizer_id]
  exact E.base.isClosed_centralizer y

private theorem twistedFibreCentralizer_closed {x : E.base.G}
    (hx : E.base.IsRegularSemisimple x) (a : SimilitudeRegularFibreChoices E x)
    (z : twistedFibre E x) :
    IsClosed (twistedCentralizer E.action.toMonoidHom z.val : Set E.upper.G) :=
  E.isClosed_normTwistedCentralizer hx (a.twistedFrame z).val (a.twistedFrame z).property z.property.1

private theorem exists_regularFibreMeasures (hE : UnramifiedSimilitudeHaarUnimodular E)
    {x : E.base.G} (hx : E.base.IsRegularSemisimple x) (a : SimilitudeRegularFibreChoices E x) :
    Nonempty (SimilitudeRegularFibreMeasures E x hx a) := by
  let eF := ordinaryFrameEquiv hx a
  let eL := twistedFrameEquiv hx a
  have : E.base.normalizedHaar.IsHaarMeasure := by unfold SimilitudeModel.normalizedHaar; infer_instance
  have : E.upper.normalizedHaar.IsHaarMeasure := by unfold SimilitudeModel.normalizedHaar; infer_instance
  have := hE.1
  have := hE.2
  have := a.referenceHaar
  have : a.reference.IsMulRightInvariant :=
    isMulRightInvariant_of_forall_mul_comm a.reference (E.base.centralizer_mul_comm hx)
  obtain ⟨oF, hoF⟩ := exists_orbitalMeasures (MonoidHom.id E.base.G) E.base.normalizedHaar
    (fun y => a.reference.map (eF y)) (fun y => ordinaryCentralizer_closed y.val)
    (fun y => (eF y).isHaarMeasure_map a.reference) (fun y => isMulRightInvariant_map (eF y) a.reference)
  obtain ⟨oL, hoL⟩ := exists_orbitalMeasures E.action.toMonoidHom E.upper.normalizedHaar
    (fun z => a.reference.map (eL z)) (twistedFibreCentralizer_closed hx a)
    (fun z => (eL z).isHaarMeasure_map a.reference) (fun z => isMulRightInvariant_map (eL z) a.reference)
  exact ⟨⟨oF, oL, fun y => congrFun hoF y, fun z => congrFun hoL z⟩⟩

private def orbitCentralizerConj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (θ : G →* G) {y z g : G} (h : twistedConj θ g y = z) :
    twistedCentralizer θ y ≃ₜ* twistedCentralizer θ z := by
  subst z
  exact Langlands.BaseChange.twistedCentralizerConj θ y g

private theorem orbitCentralizerConj_val {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (θ : G →* G) {y z g : G} (h : twistedConj θ g y = z)
    (t : twistedCentralizer θ y) : (orbitCentralizerConj θ h t).val = g⁻¹ * t.val * g := by
  subst z
  exact Langlands.BaseChange.twistedCentralizerConj_apply_coe θ y g t

private theorem conjugateFrame_eq {G : Type*} [Group G] {p t a b g r s : G}
    (ha : MulAut.conj a p = r) (hb : MulAut.conj b p = s) (h : s = g⁻¹ * r * g)
    (hc : ∀ w, Commute w p → Commute w t) :
    g⁻¹ * (MulAut.conj a t) * g = MulAut.conj b t := by
  simp only [MulAut.conj_apply] at ha hb ⊢
  let w := b⁻¹ * g⁻¹ * a
  have hw : w * p * w⁻¹ = p := calc
    _ = b⁻¹ * (g⁻¹ * (a * p * a⁻¹) * g) * b := by dsimp [w]; group
    _ = p := by rw [ha, ← h, ← hb]; group
  have hwp : Commute w p := mul_inv_eq_iff_eq_mul.mp hw
  calc
    _ = b * (w * t * w⁻¹) * b⁻¹ := by dsimp [w]; group
    _ = _ := by rw [(hc w hwp).eq, mul_assoc t w w⁻¹, mul_inv_cancel, mul_one]

omit [NeZero n] in
private theorem similitudeCentralizerId_val (y : E.base.G) (t : E.base.centralizer y) :
    (similitudeCentralizerId E y t).val = t.val := by
  have aux (H J : Subgroup E.base.G) (h : H = J) (t : H) :
      ((by rw [← h] : H ≃ₜ* J) t).val = t.val := by subst J; rfl
  exact aux _ _ (twistedCentralizer_id y).symm t

private theorem ordinaryFrameEquiv_matrixUnit {x : E.base.G} (hx : E.base.IsRegularSemisimple x)
    (a : SimilitudeRegularFibreChoices E x) (y : ordinaryFibre E x) (t : E.base.centralizer x) :
    E.base.matrixUnit (ordinaryFrameEquiv hx a y t).val =
      MulAut.conj (a.ordinaryFrame y).val (E.base.matrixUnit t.val) := by
  change E.base.matrixUnit (similitudeCentralizerId E y.val
    (E.base.centralizerConj hx (a.ordinaryFrame y).val (a.ordinaryFrame y).property
      y.property.1 t)).val = _
  rw [similitudeCentralizerId_val, E.base.centralizerConj_matrixUnit]

private theorem ordinaryFrameEquiv_trans {x : E.base.G} (hx : E.base.IsRegularSemisimple x)
    (a b : SimilitudeRegularFibreChoices E x) (y z : ordinaryFibre E x) (g : E.base.G)
    (h : twistedConj (MonoidHom.id E.base.G) g y.val = z.val) :
    (ordinaryFrameEquiv hx a y).trans (orbitCentralizerConj (MonoidHom.id E.base.G) h) =
      ordinaryFrameEquiv hx b z := by
  apply ContinuousMulEquiv.ext
  intro t
  apply Subtype.ext
  apply E.base.matrixUnit_injective
  change E.base.matrixUnit (orbitCentralizerConj _ h (ordinaryFrameEquiv hx a y t)).val =
    E.base.matrixUnit (ordinaryFrameEquiv hx b z t).val
  rw [orbitCentralizerConj_val, map_mul, map_mul, map_inv, ordinaryFrameEquiv_matrixUnit,
    ordinaryFrameEquiv_matrixUnit]
  have hmatrix : E.base.matrixUnit z.val =
      (E.base.matrixUnit g)⁻¹ * E.base.matrixUnit y.val * E.base.matrixUnit g := by
    simpa only [twistedConj_apply, MonoidHom.id_apply, map_mul, map_inv] using
      congrArg E.base.matrixUnit h.symm
  exact conjugateFrame_eq (a.ordinaryFrame y).property (b.ordinaryFrame z).property hmatrix
    (fun w hw => Commute.units_of_val (E.base.unitary.commute_of_commute_regular hx hw.units_val
      (E.base.mem_centralizer_iff.mp t.property).units_val))

private theorem twistedFrameEquiv_trans {x : E.base.G} (hx : E.base.IsRegularSemisimple x)
    (a b : SimilitudeRegularFibreChoices E x) (y z : twistedFibre E x) (g : E.upper.G)
    (h : twistedConj E.action.toMonoidHom g y.val = z.val) :
    (twistedFrameEquiv hx a y).trans (orbitCentralizerConj E.action.toMonoidHom h) =
      twistedFrameEquiv hx b z := by
  apply ContinuousMulEquiv.ext
  intro t
  apply Subtype.ext
  apply E.upper.matrixUnit_injective
  change E.upper.matrixUnit (orbitCentralizerConj _ h (twistedFrameEquiv hx a y t)).val =
    E.upper.matrixUnit (twistedFrameEquiv hx b z t).val
  rw [orbitCentralizerConj_val, map_mul, map_mul, map_inv]
  simp only [twistedFrameEquiv]
  have hn : E.norm z.val = g⁻¹ * E.norm y.val * g := by
    rw [← h]
    change orderedNorm E.action E.degree (g⁻¹ * y.val * E.action g) =
      g⁻¹ * orderedNorm E.action E.degree y.val * g
    rw [orderedNorm_twistedConj, E.action_period, MulAut.one_apply]
  have ht : Commute (E.ambientExtend (E.base.matrixUnit t.val))
      (E.upper.matrixUnit (E.baseChange x)) := by
    rw [E.baseChange_matrixUnit]
    exact (E.base.mem_centralizer_iff.mp t.property).map E.ambientExtend
  exact conjugateFrame_eq (a.twistedFrame y).property (b.twistedFrame z).property
    (by simpa only [map_mul, map_inv] using congrArg E.upper.matrixUnit hn)
    (fun w hw => Commute.units_of_val (E.upper.unitary.commute_of_commute_regular
      (E.regular_baseChange hx) hw.units_val ht.units_val))

private theorem reindexFibre {G : Type*} [Group G] {θ : G →* G} {X : Set G}
    (r s : ConjugacyRepresentatives θ X) :
    ∃ e : Fin r.count ≃ Fin s.count,
      ∀ i, IsTwistedConjugate ⊤ θ (r.rep i).val (s.rep (e i)).val := by
  classical
  choose dest hdest using fun i => s.covers (r.rep i)
  have hinj : Function.Injective dest := by
    intro i j h
    apply r.distinct
    exact (hdest i).symm.trans (h ▸ hdest j)
  have hsurj : Function.Surjective dest := by
    intro j
    obtain ⟨i, hi⟩ := r.covers (s.rep j)
    exact ⟨i, s.distinct _ _ ((hdest i).trans hi)⟩
  exact ⟨Equiv.ofBijective dest ⟨hinj, hsurj⟩, fun i => (hdest i).symm⟩

section CompareOrbits

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {θ : G →* G} {μ : Measure G}
  [μ.IsMulLeftInvariant]

private theorem compare_conjugateOrbit {y z g : G} (h : twistedConj θ g y = z)
    (hClosed : IsClosed (twistedCentralizer θ z : Set G))
    {m : Measure (twistedCentralizer θ y)} {m' : Measure (twistedCentralizer θ z)}
    [m.IsHaarMeasure] [m.IsMulRightInvariant] [m'.IsMulRightInvariant]
    {ν : Measure (LeftQuotient (twistedCentralizer θ y))}
    {ν' : Measure (LeftQuotient (twistedCentralizer θ z))}
    (hν : IsCompatible (twistedCentralizer θ y) μ m ν)
    (hν' : IsCompatible (twistedCentralizer θ z) μ m' ν')
    (q : ℝ≥0) (hq : 0 < q) (hm : m' = q • m.map (orbitCentralizerConj θ h)) (f : G → ℂ) :
    (Integrable (twistedOrbitFunction θ y f) ν ↔ Integrable (twistedOrbitFunction θ z f) ν') ∧
      twistedOrbitalIntegral θ z ν' f = ((q : ℝ)⁻¹ : ℝ) • twistedOrbitalIntegral θ y ν f := by
  subst z
  let e := Langlands.BaseChange.twistedCentralizerConj θ y g
  let m₀ := m.map e
  let ν₀ := ν.map (Langlands.BaseChange.twistedOrbitQuotientConj θ y g)
  let : LocallyCompactSpace (twistedCentralizer θ (twistedConj θ g y)) := hClosed.locallyCompactSpace
  have : m₀.IsHaarMeasure := e.isHaarMeasure_map m
  have : m₀.IsMulRightInvariant := isMulRightInvariant_map e m
  have hν₀ : IsCompatible (twistedCentralizer θ (twistedConj θ g y)) μ m₀ ν₀ :=
    Langlands.BaseChange.isCompatible_map_twistedConj θ y g m m₀ μ rfl ν hν
  change m' = q • m₀ at hm
  have hs : q • ν' = ν₀ :=
    (hν₀.smul_eq_smul hClosed hν' (a := 1) (by simp) hm).trans (one_smul _ _)
  have hs' : ν' = q⁻¹ • ν₀ := by rw [← hs, smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
  have hInv : ((q⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (inv_ne_zero hq.ne')
  have horbit := Langlands.BaseChange.twistedOrbitalIntegral_map_conj θ y g ν f
  rw [hs']
  constructor
  · exact horbit.1.symm.trans (integrable_smul_measure hInv ENNReal.coe_ne_top).symm
  · rw [twistedOrbitalIntegral_smul_measure, horbit.2, NNReal.coe_inv]

private theorem compareFibreSums {X : Set G} (r s : ConjugacyRepresentatives θ X)
    (o o' : RegularOrbitalMeasures θ μ X)
    (hClosed : ∀ z : X, IsClosed (twistedCentralizer θ z.val : Set G))
    (q : ℝ≥0) (hq : 0 < q)
    (hTransport : ∀ (y z : X) (g : G) (h : twistedConj θ g y.val = z.val),
      o'.centralizer z = q • (o.centralizer y).map (orbitCentralizerConj θ h))
    (f : G → ℂ) :
    ((∀ i, Integrable (twistedOrbitFunction θ (r.rep i).val f) (o.quotient (r.rep i))) ↔
      (∀ j, Integrable (twistedOrbitFunction θ (s.rep j).val f) (o'.quotient (s.rep j)))) ∧
    s.signedOrbitalIntegral o' (fun _ => 1) f =
      ((q : ℝ)⁻¹ : ℝ) • r.signedOrbitalIntegral o (fun _ => 1) f := by
  obtain ⟨e, he⟩ := reindexFibre r s
  let term (w : RegularOrbitalMeasures θ μ X) (y : X) :=
    twistedOrbitalIntegral θ y.val (w.quotient y) f
  have hcompare (i : Fin r.count) :
      (Integrable (twistedOrbitFunction θ (r.rep i).val f) (o.quotient (r.rep i)) ↔
        Integrable (twistedOrbitFunction θ (s.rep (e i)).val f) (o'.quotient (s.rep (e i)))) ∧
      term o' (s.rep (e i)) = ((q : ℝ)⁻¹ : ℝ) • term o (r.rep i) := by
    let y := r.rep i
    let z := s.rep (e i)
    obtain ⟨g, -, hg⟩ := he i
    have h : twistedConj θ g y.val = z.val := hg
    have := o.haar y
    have := o.rightInvariant y
    have := o'.rightInvariant z
    exact compare_conjugateOrbit h (hClosed z) (o.compatible y) (o'.compatible z) q hq
      (hTransport y z g h) f
  constructor
  · constructor
    · intro hf j
      obtain ⟨i, rfl⟩ := e.surjective j
      exact (hcompare i).1.mp (hf i)
    · intro hf i
      exact (hcompare i).1.mpr (hf (e i))
  · simp only [ConjugacyRepresentatives.signedOrbitalIntegral, one_mul, Finset.smul_sum]
    calc
      (∑ j, term o' (s.rep j)) = ∑ i, term o' (s.rep (e i)) :=
        (Equiv.sum_comp e (fun j => term o' (s.rep j))).symm
      _ = ∑ i, ((q : ℝ)⁻¹ : ℝ) • term o (r.rep i) := Finset.sum_congr rfl fun i _ => (hcompare i).2

end CompareOrbits

private theorem transport_centralizer_measure {C H H' : Type*} [Group C] [Group H] [Group H']
    [TopologicalSpace C] [TopologicalSpace H] [TopologicalSpace H']
    [MeasurableSpace C] [MeasurableSpace H] [MeasurableSpace H']
    [BorelSpace C] [BorelSpace H] [BorelSpace H']
    (a : C ≃ₜ* H) (b : C ≃ₜ* H') (e : H ≃ₜ* H') (h : a.trans e = b)
    {m m' : Measure C} {q : ℝ≥0} (hm : m' = q • m) :
    m'.map b = q • (m.map a).map e := by
  have hb : Measurable (b : C → H') := b.continuous.measurable
  have he : Measurable (e : H → H') := e.continuous.measurable
  have ha : Measurable (a : C → H) := a.continuous.measurable
  rw [hm, Measure.map_smul q hb.aemeasurable, Measure.map_map he ha]
  rw [← h]
  rfl

/-- Unimodularity supplies the ambient hypothesis for existence, and compatibility
determines the change in each orbital integral under transported Haar scaling. -/
theorem similitudeRegularFibreNormalization_of_unimodular
    (hE : UnramifiedSimilitudeHaarUnimodular E) : SimilitudeRegularFibreNormalization E := by
  intro x hx
  refine ⟨exists_regularFibreMeasures hE hx, ?_⟩
  intro a b o o' q hq hm f φ
  change b.reference = q • a.reference at hm
  have hF := compareFibreSums a.ordinary b.ordinary o.ordinary o'.ordinary
    (fun z => ordinaryCentralizer_closed z.val) q hq (fun y z g h => by
      rw [o.ordinaryTransport y, o'.ordinaryTransport z]
      exact transport_centralizer_measure (ordinaryFrameEquiv hx a y) (ordinaryFrameEquiv hx b z)
        (orbitCentralizerConj _ h) (ordinaryFrameEquiv_trans hx a b y z g h) hm) f
  have hL := compareFibreSums a.twisted b.twisted o.twisted o'.twisted
    (twistedFibreCentralizer_closed hx b) q hq (fun y z g h => by
      rw [o.twistedTransport y, o'.twistedTransport z]
      exact transport_centralizer_measure (twistedFrameEquiv hx a y) (twistedFrameEquiv hx b z)
        (orbitCentralizerConj _ h) (twistedFrameEquiv_trans hx a b y z g h) hm) φ
  exact ⟨and_congr hF.1 hL.1, hF.2, hL.2⟩

/-- The two normalized ambient measures give compatible regular fibre measures. -/
theorem similitudeRegularFibreNormalization
    (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n) :
    SimilitudeRegularFibreNormalization E :=
  similitudeRegularFibreNormalization_of_unimodular
    ⟨E.base.normalizedHaar_isMulRightInvariant, E.upper.normalizedHaar_isMulRightInvariant⟩

end Langlands.BaseChange.Unitary
