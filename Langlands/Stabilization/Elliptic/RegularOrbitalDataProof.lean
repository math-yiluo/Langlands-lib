import Langlands.Stabilization.Elliptic.RegularCentralizerTransport
import Langlands.Stabilization.Elliptic.SL2.TransportedMeasures
import Langlands.Stabilization.Elliptic.SL2.MeasuresCancellation
import Langlands.Stabilization.Coefficient.KerOneProof
import Langlands.Endoscopy.LocalDuality.ComponentsProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof

/-! # Orbital data with transported centralizer measures in the regular stable classes -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open GroupScheme Global TraceFormula BaseChange
open scoped CategoryTheory.MonObj TensorProduct NNReal ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

section Tau

/-- The relative Tamagawa factor of a finitely generated character module is positive. -/
theorem tauOne_pos {F M : Type} [Field F] [NumberField F] [AddCommGroup M] [Module.Finite ℤ M]
    (ρ : Representation ℤ Gal(AlgebraicClosure F/F) M)
    (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F))) :
    0 < Coefficient.tauOne ρ hρ := by
  have : Finite (Endoscopy.LocalDuality.Components ρ) :=
    (Endoscopy.LocalDuality.componentDuality ρ).2.1
  have : Finite (Coefficient.kerOne ρ hρ) := (Coefficient.kerOneFacts ρ hρ).1
  unfold Coefficient.tauOne
  apply div_pos <;> exact_mod_cast Nat.card_pos

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

theorem tauOne_torusAction_pos (a : AlgebraicFundamentalGroup.Choice F G) :
    0 < Coefficient.tauOne (torusAction a) (torusAction_open a) := by
  have : Module.Finite ℤ (a.lattice (AlgebraicClosure F)) :=
    (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1).finite_cocharacterLattice
  exact tauOne_pos _ _

theorem tauOne_centreAction_pos (a : AlgebraicFundamentalGroup.Choice F G) :
    0 < Coefficient.tauOne (centreAction a) (centreAction_open a) := by
  have : Module.Finite ℤ (a.atChoice (AlgebraicClosure F)) := a.atChoice_finite _
  exact tauOne_pos _ _

end Tau

section Orbital

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H] {S : Set H}

/-- Comparison of orbital values for families over equal ambient measures. -/
theorem orbitalValue_eq_smul_of_eq {dg dg' : Measure H} (hdg : dg = dg')
    (m : RegularOrbitalMeasures (MonoidHom.id H) dg S)
    (n : RegularOrbitalMeasures (MonoidHom.id H) dg' S) (x : S) {c : ℝ≥0}
    (hc : n.centralizer x = c • m.centralizer x) (f : H → ℂ) :
    orbitalValue m f x = (c : ℂ) * orbitalValue n f x := by
  subst hdg
  exact orbitalValue_eq_smul m n x hc f

end Orbital

variable {F : Type} [Field F] [NumberField F]
  {J G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

/-- The Haar measure of an adelic volume of a connected reductive group is right invariant. -/
theorem AdelicVolume.isMulRightInvariant_full [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (dg : AdelicVolume F G) : dg.full.IsMulRightInvariant := by
  have := dg.haar
  have : (Measure.haar : Measure (AdelicGroupPoints F G)).IsMulRightInvariant :=
    AdelicGroupPoints.adelicHaarUnimodularity.2 F G hG
  rw [isMulLeftInvariant_eq_smul dg.full Measure.haar]
  infer_instance

namespace InnerIdentification

/-- Identifications that carry the torus image along two conjugators of the same point
coincide. -/
theorem carried_equiv_eq {e : InnerIdentification J G} {z : StrongClass F J}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine z.rep.a.torus.toGrp.X.left] [LocallyOfFiniteType z.rep.a.torus.toGrp.X.hom]
    {x : AdelicGroupPoints F G} {g g' : OverAdeles F G}
    {φ φ' : AdelicGroupPoints F z.rep.a.torus.toGrp ≃ₜ* twistedCentralizer (MonoidHom.id _) x}
    (hg : g * TensorGaloisPoint.extend F K (Adeles F) G x * g⁻¹ =
      geometricDiagonal F G (e.point z))
    (hφ : ∀ t, g * TensorGaloisPoint.extend F K (Adeles F) G (φ t).val * g⁻¹ = e.torusMap z t)
    (hg' : g' * TensorGaloisPoint.extend F K (Adeles F) G x * g'⁻¹ =
      geometricDiagonal F G (e.point z))
    (hφ' : ∀ t, g' * TensorGaloisPoint.extend F K (Adeles F) G (φ' t).val * g'⁻¹ =
      e.torusMap z t) :
    φ' = φ :=
  DFunLike.ext _ _ fun t => Subtype.ext (TensorGaloisPoint.extend_injective F K (Adeles F) G (by
    have h1 : TensorGaloisPoint.extend F K (Adeles F) G (φ t).val =
        g⁻¹ * e.torusMap z t * g := by
      rw [← hφ t]; group
    have h2 : TensorGaloisPoint.extend F K (Adeles F) G (φ' t).val =
        g'⁻¹ * e.torusMap z t * g' := by
      rw [← hφ' t]; group
    rw [h1, h2, conj_torusMap_congr hg hg' t]))

variable (e : InnerIdentification J G)

/-- A chosen conjugator over the geometric adeles of a point of the adelic locus. -/
def conjugator (z : StrongClass F J) (x : adelicLocus F G (e.image z)) : OverAdeles F G :=
  (e.exists_conjugator z x).choose

theorem conjugator_spec (z : StrongClass F J) (x : adelicLocus F G (e.image z)) :
    e.conjugator z x * TensorGaloisPoint.extend F K (Adeles F) G x.val * (e.conjugator z x)⁻¹ =
      geometricDiagonal F G (e.point z) :=
  (e.exists_conjugator z x).choose_spec

/-- The torus measure transported to the centralizer of a point of the adelic locus. -/
def transportedCentralizer [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (z : StrongClass F J)
    (dt : AdelicVolume F z.rep.a.torus.toGrp) (x : adelicLocus F G (e.image z)) :
    Measure (twistedCentralizer (MonoidHom.id _) x.val) :=
  letI := dt.affine
  letI := dt.finiteType
  dt.full.map (centralizerEquiv hG (e.conjugator_spec z x))

theorem transportedCentralizer_properties [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (z : StrongClass F J)
    (dt : AdelicVolume F z.rep.a.torus.toGrp) (x : adelicLocus F G (e.image z)) :
    (e.transportedCentralizer hG z dt x).IsHaarMeasure ∧
      (e.transportedCentralizer hG z dt x).Regular ∧
      (e.transportedCentralizer hG z dt x).IsMulRightInvariant :=
  letI := dt.affine
  letI := dt.finiteType
  letI := dt.haar
  SL2.map_haar_regular_rightInvariant dt.full (centralizerEquiv hG (e.conjugator_spec z x))
    mul_comm

/-- Conjugating the point carries the transported measure along. -/
theorem transportedCentralizer_twistedConj [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (z : StrongClass F J)
    (dt : AdelicVolume F z.rep.a.torus.toGrp) (x : adelicLocus F G (e.image z))
    (k : AdelicGroupPoints F G)
    (h : twistedConj (MonoidHom.id _) k x.val ∈ adelicLocus F G (e.image z)) :
    e.transportedCentralizer hG z dt ⟨_, h⟩ =
      (e.transportedCentralizer hG z dt x).map
        (BaseChange.twistedCentralizerConj (MonoidHom.id _) x.val k) := by
  have := dt.affine
  have := dt.finiteType
  have hφ : ⇑(centralizerEquiv hG (e.conjugator_spec z ⟨_, h⟩)) =
      ⇑(BaseChange.twistedCentralizerConj (MonoidHom.id _) x.val k) ∘
        ⇑(centralizerEquiv hG (e.conjugator_spec z x)) :=
    (congrArg DFunLike.coe (centralizerEquiv_congr hG
      (conj_extend_twistedConj (e.conjugator_spec z x) k) (e.conjugator_spec z ⟨_, h⟩))).trans
      (centralizerEquiv_twistedConj hG (e.conjugator_spec z x) k)
  have h1 : Measurable ⇑(BaseChange.twistedCentralizerConj (MonoidHom.id _) x.val k) :=
    (map_continuous _).measurable
  have h2 : Measurable ⇑(centralizerEquiv hG (e.conjugator_spec z x)) :=
    (map_continuous _).measurable
  unfold transportedCentralizer
  rw [Measure.map_map h1 h2, ← hφ]

theorem exists_compatible_quotient [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (z : StrongClass F J) (dg : AdelicVolume F G)
    (dt : AdelicVolume F z.rep.a.torus.toGrp) (x : adelicLocus F G (e.image z)) :
    let _ := (e.transportedCentralizer_properties hG z dt x).2.2
    ∃ ν : Measure (QuotientIntegration.LeftQuotient
        (twistedCentralizer (MonoidHom.id (AdelicGroupPoints F G)) x.val)),
      QuotientIntegration.IsCompatible _ dg.full (e.transportedCentralizer hG z dt x) ν := by
  intro _
  obtain ⟨h1, h2, h3⟩ := e.transportedCentralizer_properties hG z dt x
  have := dg.haar
  have := AdelicVolume.isMulRightInvariant_full hG dg
  exact QuotientIntegration.compatibleMeasureExists _
    (isClosed_twistedCentralizer (MonoidHom.id _) continuous_id x.val) dg.full
    (e.transportedCentralizer hG z dt x)

/-- Orbital data whose centralizer measures are transported from given torus volumes,
with arbitrary compatible quotient measures and representatives. -/
def transportedData [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (dg : AdelicVolume F G)
    (dt : ∀ z : StrongClass F J, AdelicVolume F z.rep.a.torus.toGrp) :
    RegularOrbitalData e where
  dg := dg
  dt := dt
  measures z :=
    { centralizer := e.transportedCentralizer hG z (dt z)
      quotient := fun x => Classical.choose (e.exists_compatible_quotient hG z dg (dt z) x)
      haar := fun x => (e.transportedCentralizer_properties hG z (dt z) x).1
      rightInvariant := fun x => (e.transportedCentralizer_properties hG z (dt z) x).2.2
      compatible := fun x =>
        Classical.choose_spec (e.exists_compatible_quotient hG z dg (dt z) x) }
  carried z x := by
    unfold Carried
    let := (dt z).affine
    let := (dt z).finiteType
    exact ⟨e.conjugator z x, centralizerEquiv hG (e.conjugator_spec z x), e.conjugator_spec z x,
      conj_extend_centralizerEquiv hG (e.conjugator_spec z x), rfl⟩
  conjugate z x k h := e.transportedCentralizer_twistedConj hG z (dt z) x k h
  rational z c := ⟨_, Classical.choose_spec (ConjClasses.exists_rep c.val)⟩
  adelic z a := ⟨_, Classical.choose_spec (ConjClasses.exists_rep a.val)⟩

end InnerIdentification

namespace RegularOrbitalData

variable {e : InnerIdentification J G}

/-- At each point of the locus, the centralizer measures of two orbital data differ by the
ratio of the torus covolumes. -/
theorem centralizer_eq_smul [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (m n : RegularOrbitalData e) (z : StrongClass F J) (x : adelicLocus F G (e.image z)) :
    ∃ c : ℝ≥0, (n.measures z).centralizer x = c • (m.measures z).centralizer x ∧
      (n.dt z).covolume = c * (m.dt z).covolume := by
  have hT := z.rep.a.isMaximal.1.isConnectedReductive_of_fieldSplitting
  obtain ⟨g, φ, hg, hφ, hm⟩ := m.carried z x
  obtain ⟨g', φ', hg', hφ', hn⟩ := n.carried z x
  have := (m.dt z).affine
  have := (m.dt z).finiteType
  obtain rfl := InnerIdentification.carried_equiv_eq hg hφ hg' hφ'
  have := (m.dt z).haar
  have := (n.dt z).haar
  have hc := isMulLeftInvariant_eq_smul (n.dt z).full (m.dt z).full
  have hpos := haarScalarFactor_pos_of_isHaarMeasure (n.dt z).full (m.dt z).full
  generalize haarScalarFactor (n.dt z).full (m.dt z).full = c at hc hpos
  refine ⟨c, ?_, ?_⟩
  · rw [hn, hm, hc, Measure.map_smul]
    exact φ'.continuous.measurable.aemeasurable
  · refine ((adelicVolume F _ hT).2.2.1 (m.dt z) (n.dt z) _ (NNReal.coe_pos.mpr hpos)).1 ?_
    rw [ENNReal.ofReal_coe_nnreal, ← ENNReal.smul_def]
    exact hc

/-- The covolume-weighted orbital value is the same for two orbital data over the same
ambient measure, and at any two conjugate points. -/
theorem covolume_mul_orbitalValue [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (m n : RegularOrbitalData e) (hdg : m.dg.full = n.dg.full)
    (f : AdelicGroupPoints F G → ℂ) (z : StrongClass F J)
    (x y : adelicLocus F G (e.image z)) (hxy : IsConj x.val y.val) :
    ((m.dt z).covolume : ℂ) * orbitalValue (m.measures z) f x =
      ((n.dt z).covolume : ℂ) * orbitalValue (n.measures z) f y := by
  obtain ⟨c, hc, hcov⟩ := centralizer_eq_smul m n z x
  have := n.dg.haar
  rw [orbitalValue_eq_smul_of_eq hdg (m.measures z) (n.measures z) x hc f,
    orbitalValue_of_isConj (n.measures z) (n.conjugate z) f hxy, hcov]
  push_cast
  ring

theorem covolume_mul_orbital [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (m n : RegularOrbitalData e) (hdg : m.dg.full = n.dg.full)
    (f : AdelicGroupPoints F G → ℂ) (z : StrongClass F J) (a : AdelicClasses F G (e.image z)) :
    ((m.dt z).covolume : ℂ) * m.orbital f z a = ((n.dt z).covolume : ℂ) * n.orbital f z a :=
  covolume_mul_orbitalValue m n hdg f z _ _
    (ConjClasses.mk_eq_mk_iff_isConj.mp ((m.adelic z a).property.trans
      (n.adelic z a).property.symm))

theorem rationalValue_eq [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (m : RegularOrbitalData e) (f : AdelicGroupPoints F G → ℂ) (z : StrongClass F J)
    (c : RationalClasses F G (e.image z)) :
    m.rationalValue f z c =
      ((m.dt z).covolume : ℂ) * m.orbital f z (localize F G (e.image z) c) := by
  have := m.dg.haar
  have h : ConjClasses.mk (m.adelic z (localize F G (e.image z) c)).val =
      ConjClasses.mk (extendSection F G (Adeles F) (m.rational z c).val) := by
    rw [(m.adelic z _).property]
    change ConjClasses.map (extendSection F G (Adeles F)) c.val =
      ConjClasses.map (extendSection F G (Adeles F)) (ConjClasses.mk (m.rational z c).val)
    rw [(m.rational z c).property]
  unfold rationalValue orbital
  congr 1
  exact orbitalValue_of_isConj (m.measures z) (m.conjugate z) f
    (ConjClasses.mk_eq_mk_iff_isConj.mp h)

end RegularOrbitalData

/-- Existence of orbital data with prescribed ambient and torus volumes, simultaneous
normalization of the masses, and independence of the regular orbital products. -/
theorem regularOrbitalData : RegularOrbitalDataStatement := by
  intro F _ _ J G _ _ e _ hG
  have hvol (z : StrongClass F J) :=
    (adelicVolume F _ z.rep.a.isMaximal.1.isConnectedReductive_of_fieldSplitting).2.2.2 _
      (Rat.cast_pos.mpr (tauOne_torusAction_pos z.rep.a))
  choose dtOno hdtOno using hvol
  refine ⟨fun dg dt => ⟨e.transportedData hG dg dt, rfl, rfl⟩,
    fun dg => ⟨e.transportedData hG dg dtOno, rfl, hdtOno⟩, fun a => ?_,
    fun m n hdg f _ _ => ?_⟩
  · obtain ⟨dg, hdg⟩ :=
      (adelicVolume F G hG).2.2.2 _ (Rat.cast_pos.mpr (tauOne_centreAction_pos a))
    exact ⟨e.transportedData hG dg dtOno, hdtOno, hdg⟩
  · refine ⟨?_, fun z => ⟨?_, fun hOno => ?_, RegularOrbitalData.covolume_mul_orbital m n hdg f z,
      RegularOrbitalData.rationalValue_eq m f z⟩⟩
    · unfold RegularOrbitalData.regularTerm
      refine finsum_congr fun z => finsum_congr fun c => ?_
      rw [RegularOrbitalData.rationalValue_eq, RegularOrbitalData.rationalValue_eq,
        RegularOrbitalData.covolume_mul_orbital m n hdg]
    · funext a
      unfold RegularOrbitalData.normalized
      rw [RegularOrbitalData.covolume_mul_orbital m n hdg]
    · funext a
      have h := hOno z
      unfold OnoVolume at h
      have hτ : (Coefficient.tauOne (torusAction z.rep.a) (torusAction_open z.rep.a) : ℂ) ≠ 0 :=
        Rat.cast_ne_zero.mpr (tauOne_torusAction_pos z.rep.a).ne'
      unfold RegularOrbitalData.normalized
      rw [h, Complex.ofReal_ratCast, mul_div_cancel_left₀ _ hτ]

end Langlands.Stabilization.Elliptic
