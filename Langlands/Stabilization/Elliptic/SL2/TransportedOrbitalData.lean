import Langlands.Stabilization.Elliptic.SL2.TransportedMeasures

/-! # Orbital data with centralizer measures transported from the norm-one tori -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open Global TraceFormula BaseChange Endoscopy.EllipticSL2 MeasureTheory MeasureTheory.Measure
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped CategoryTheory.MonObj MatrixGroups

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable {F : Type} [Field F] [NumberField F] {p : ∀ E : Quadratics F, Presentation E}
  {I : TraceIndex p}

private local instance : _root_.AlgebraicGeometry.IsAffine (group F).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of F)

/-- The ambient Haar measure of a volume on `SL₂` is right invariant, since `SL₂` is
connected reductive and hence its adelic points are unimodular. -/
theorem AdelicVolume.isMulRightInvariant_full (dg : AdelicVolume F (group F)) :
    dg.full.IsMulRightInvariant := by
  let := dg.finiteType
  have := dg.haar
  have : (Measure.haar : Measure (AdelicGroupPoints F (group F))).IsMulRightInvariant :=
    AdelicGroupPoints.adelicHaarUnimodularity.2 F (group F)
      (GroupScheme.SpecialLinear.isConnectedReductive F (Fin 2) 0)
  rw [isMulLeftInvariant_eq_smul dg.full Measure.haar]
  infer_instance

/-- Transport from a torus point, in conjugation form. -/
theorem transports_base_iff {v : TorusPoints p} {y : SL(2, Adeles F)}
    {g : GL (Fin 2) (Adeles F)} :
    Transports (Matrix.SpecialLinearGroup.map (diagonal F) (embed (p v.1).d v.2.val)) y g ↔
      conjSL g (embed _ (adelicTorusPoint v.2.val)) = y := by
  rw [transports_iff, map_embed_eq]

variable [LocallyOfFiniteType (group F).X.hom]

/-- The transported measures at the two torus points of a trace agree. -/
theorem transportedMeasure_fibre (V : TorusVolumes p) {x : AdelicGroupPoints F (group F)}
    (v w : TorusPoints p) (hvw : I.tr w = I.tr v) {g g' : GL (Fin 2) (Adeles F)}
    (hg : conjSL g (embed _ (adelicTorusPoint v.2.val)) = coordinates F (Adeles F) x)
    (hg' : conjSL g' (embed _ (adelicTorusPoint w.2.val)) = coordinates F (Adeles F) x) :
    transportedMeasure (V w.1) (isUnit_adelicTorusPoint_im w.2.property) hg' =
      transportedMeasure (V v.1) (isUnit_adelicTorusPoint_im v.2.property) hg := by
  obtain ⟨E, z⟩ := v
  obtain ⟨u, hu, -, hfib⟩ := I.fibre E z
  rcases (hfib w).mp hvw with rfl | rfl
  · exact transportedMeasure_eq (V E) _ _ (Or.inl rfl) hg hg'
  · exact transportedMeasure_eq (V E) _ _
      (Or.inr (by rw [hu, adelicTorusPoint_inv])) hg hg'

/-- Every point of the adelic locus of a trace is conjugate under `GL₂(𝔸_F)` to the
diagonal image of each torus point of that trace. -/
abbrev TransportersExist (I : TraceIndex p) : Prop :=
  ∀ (v : TorusPoints p) (x : AdelicGroupPoints F (group F)),
    x ∈ adelicLocus F (group F) (I.cl (I.tr v)) →
      ∃ g, conjSL g (embed _ (adelicTorusPoint v.2.val)) = coordinates F (Adeles F) x

variable (htr : TransportersExist I)

/-- A transporter from the selected torus point above the trace. -/
def chosenTransporter (t : EllipticTrace F) (x : adelicLocus F (group F) (I.cl t)) :
    GL (Fin 2) (Adeles F) :=
  Classical.choose (htr (I.above t).val x.val (by rw [(I.above t).property]; exact x.property))

omit [LocallyOfFiniteType (group F).X.hom] in
theorem chosenTransporter_spec (t : EllipticTrace F) (x : adelicLocus F (group F) (I.cl t)) :
    conjSL (chosenTransporter htr t x) (embed _ (adelicTorusPoint (I.above t).val.2.val)) =
      coordinates F (Adeles F) x.val :=
  Classical.choose_spec
    (htr (I.above t).val x.val (by rw [(I.above t).property]; exact x.property))

/-- The centralizer measure at a point of the adelic locus. -/
def centralizerAt (V : TorusVolumes p) (t : EllipticTrace F)
    (x : adelicLocus F (group F) (I.cl t)) :
    Measure (twistedCentralizer (MonoidHom.id (AdelicGroupPoints F (group F))) x.val) :=
  transportedMeasure (V (I.above t).val.1)
    (isUnit_adelicTorusPoint_im (I.above t).val.2.property) (chosenTransporter_spec htr t x)

/-- The centralizer measure is transported by every transporter from every torus
point of the trace. -/
theorem centralizerAt_eq (V : TorusVolumes p) (t : EllipticTrace F)
    (x : adelicLocus F (group F) (I.cl t)) (w : TorusPoints p) (hw : I.tr w = t)
    {g : GL (Fin 2) (Adeles F)}
    (hg : conjSL g (embed _ (adelicTorusPoint w.2.val)) = coordinates F (Adeles F) x.val) :
    centralizerAt htr V t x =
      transportedMeasure (V w.1) (isUnit_adelicTorusPoint_im w.2.property) hg :=
  (transportedMeasure_fibre V (I.above t).val w (hw.trans (I.above t).property.symm)
    (chosenTransporter_spec htr t x) hg).symm

theorem centralizerAt_properties (V : TorusVolumes p) (t : EllipticTrace F)
    (x : adelicLocus F (group F) (I.cl t)) :
    (centralizerAt htr V t x).IsHaarMeasure ∧ (centralizerAt htr V t x).Regular ∧
      (centralizerAt htr V t x).IsMulRightInvariant :=
  transportedMeasure_properties _ _ _

theorem exists_compatible_quotient (dg : AdelicVolume F (group F)) (V : TorusVolumes p)
    (t : EllipticTrace F) (x : adelicLocus F (group F) (I.cl t)) :
    let _ := (centralizerAt_properties htr V t x).2.2
    ∃ ν : Measure (QuotientIntegration.LeftQuotient
        (twistedCentralizer (MonoidHom.id (AdelicGroupPoints F (group F))) x.val)),
      QuotientIntegration.IsCompatible _ dg.full (centralizerAt htr V t x) ν := by
  intro _
  obtain ⟨h1, h2, h3⟩ := centralizerAt_properties htr V t x
  have := dg.haar
  have := AdelicVolume.isMulRightInvariant_full dg
  exact QuotientIntegration.compatibleMeasureExists _
    (isClosed_twistedCentralizer (MonoidHom.id _) continuous_id x.val) dg.full
    (centralizerAt htr V t x)

/-- Orbital data whose centralizer measures are transported from given torus
volumes, with arbitrary compatible quotient measures and representatives. -/
def transportedOrbitalData (dg : AdelicVolume F (group F)) (V : TorusVolumes p) :
    OrbitalData I dg where
  measures t :=
    { centralizer := centralizerAt htr V t
      quotient := fun x => Classical.choose (exists_compatible_quotient htr dg V t x)
      haar := fun x => (centralizerAt_properties htr V t x).1
      rightInvariant := fun x => (centralizerAt_properties htr V t x).2.2
      compatible := fun x => Classical.choose_spec (exists_compatible_quotient htr dg V t x) }
  conjugate t x g h := by
    change centralizerAt htr V t ⟨_, h⟩ = (centralizerAt htr V t x).map _
    rw [centralizerAt, centralizerAt, ← transportedMeasure_twistedConj]
    exact transportedMeasure_eq _ _ _ (Or.inl rfl) _ _
  rational t c := ⟨_, Classical.choose_spec (ConjClasses.exists_rep c.val)⟩
  adelic t a := ⟨_, Classical.choose_spec (ConjClasses.exists_rep a.val)⟩

theorem transportedOrbitalData_centralizer (dg : AdelicVolume F (group F))
    (V : TorusVolumes p) (E : Quadratics F) (z : RegularPoints (p E).d)
    (x : adelicLocus F (group F) (I.cl (I.tr ⟨E, z⟩))) {g : GL (Fin 2) (Adeles F)}
    (hg : conjSL g (embed _ (adelicTorusPoint z.val)) = coordinates F (Adeles F) x.val) :
    ((transportedOrbitalData htr dg V).measures (I.tr ⟨E, z⟩)).centralizer x =
      transportedMeasure (V E) (isUnit_adelicTorusPoint_im z.property) hg :=
  centralizerAt_eq htr V _ x ⟨E, z⟩ rfl hg

/-- The identification of a transporter sends each torus point to its conjugate. -/
theorem transports_centralizerEquiv (V : TorusVolumes p) (E : Quadratics F)
    (z : RegularPoints (p E).d) {x : AdelicGroupPoints F (group F)} {g : GL (Fin 2) (Adeles F)}
    (hg : conjSL g (embed _ (adelicTorusPoint z.val)) = coordinates F (Adeles F) x)
    (w : AdelicGroupPoints F (schemeTorus (p E).d).toGrp) :
    letI := (V E).affine
    letI := (V E).finiteType
    Transports
      (embed (algebraMap F (Adeles F) (p E).d)
        (affineTorusEquiv (p E).d (CommAlgCat.of F (Adeles F)) w))
      (coordinates F (Adeles F)
        (centralizerEquiv (isUnit_adelicTorusPoint_im z.property) hg w).val) g := by
  rw [transports_iff]
  exact ((coordinates_centralizerHom g w).trans (congrArg _ (torusEmbed_apply _ w))).symm

/-- The constructed orbital data carry the transported measures. -/
theorem transportedOrbitalData_transported (dg : AdelicVolume F (group F))
    (V : TorusVolumes p) : (transportedOrbitalData htr dg V).Transported V := by
  intro E z t base x y
  refine ⟨?_, fun g hg => ?_⟩
  · obtain ⟨g, hg⟩ := htr ⟨E, z⟩ x.val x.property
    exact ⟨g, (transports_base_iff (v := ⟨E, z⟩)).mpr hg⟩
  · have hg' : conjSL g (embed _ (adelicTorusPoint z.val)) = coordinates F (Adeles F) x.val :=
      (transports_base_iff (v := ⟨E, z⟩)).mp hg
    let := (V E).affine
    let := (V E).finiteType
    exact ⟨centralizerEquiv (isUnit_adelicTorusPoint_im z.property) hg',
      transports_centralizerEquiv V E z hg', transportedOrbitalData_centralizer htr dg V E z x hg'⟩

omit [LocallyOfFiniteType (group F).X.hom] in
/-- If transporters exist, then for every ambient volume and all torus volumes there are
orbital data with the transported centralizer measures. -/
theorem exists_transported (hI : TransportersExist I) (dg : AdelicVolume F (group F))
    (V : TorusVolumes p) : ∃ M : OrbitalData I dg, M.Transported V :=
  letI := dg.finiteType
  ⟨transportedOrbitalData hI dg V, transportedOrbitalData_transported hI dg V⟩

end Langlands.Stabilization.Elliptic.SL2
