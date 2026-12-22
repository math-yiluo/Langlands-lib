import Langlands.Stabilization.Elliptic.SL2.Measures
import Langlands.Stabilization.Elliptic.AdelicVolumeProof
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.SpecialLinearSimplyConnected

/-! # Cancellation of the torus measure scales in the regular elliptic sum of SL₂ -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped NNReal ENNReal MatrixGroups

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

namespace Langlands.Stabilization.Elliptic

section Orbital

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  {dg : Measure H} {S : Set H}

omit [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H] in
/-- The centralizer of a point of a Hausdorff topological group is closed. -/
theorem isClosed_centralizer (x : H) :
    IsClosed (twistedCentralizer (MonoidHom.id H) x : Set H) := by
  have he : (twistedCentralizer (MonoidHom.id H) x : Set H) =
      (fun h : H => h⁻¹ * x * h) ⁻¹' {x} := rfl
  rw [he]
  exact isClosed_singleton.preimage (by fun_prop)

/-- With conjugate centralizer measures, the orbital value is the same at
conjugate points of the locus. -/
theorem orbitalValue_twistedConj [dg.IsMulLeftInvariant]
    (m : RegularOrbitalMeasures (MonoidHom.id H) dg S)
    (hm : CentralizerMeasuresConjugate m) (f : H → ℂ) (x : S) (g : H)
    (h : twistedConj (MonoidHom.id H) g x.val ∈ S) :
    orbitalValue m f ⟨_, h⟩ = orbitalValue m f x := by
  let := m.rightInvariant x
  let := m.rightInvariant ⟨_, h⟩
  let := m.haar ⟨_, h⟩
  have hc := isCompatible_map_twistedConj (MonoidHom.id H) x.val g (m.centralizer x)
    (m.centralizer ⟨_, h⟩) dg (hm x g h) (m.quotient x) (m.compatible x)
  have hu := IsCompatible.unique (isClosed_centralizer _) (m.compatible ⟨_, h⟩) hc
  change orbitalIntegral _ (m.quotient ⟨_, h⟩) f = orbitalIntegral _ (m.quotient x) f
  rw [hu]
  exact (twistedOrbitalIntegral_map_conj (MonoidHom.id H) x.val g (m.quotient x) f).2

/-- The orbital value is a class function on the locus. -/
theorem orbitalValue_of_isConj [dg.IsMulLeftInvariant]
    (m : RegularOrbitalMeasures (MonoidHom.id H) dg S)
    (hm : CentralizerMeasuresConjugate m) (f : H → ℂ) {x y : S} (hxy : IsConj x.val y.val) :
    orbitalValue m f y = orbitalValue m f x := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hxy
  obtain ⟨y, hyS⟩ := y
  have hy : y = twistedConj (MonoidHom.id H) c⁻¹ x.val := by
    rw [twistedConj_apply, MonoidHom.id_apply, inv_inv]
    exact hc.symm
  subst hy
  exact orbitalValue_twistedConj m hm f x c⁻¹ hyS

/-- Scaling the centralizer measure at a point by `c` scales the orbital value
there by `c⁻¹`. -/
theorem orbitalValue_eq_smul (m n : RegularOrbitalMeasures (MonoidHom.id H) dg S)
    (x : S) {c : ℝ≥0} (hc : n.centralizer x = c • m.centralizer x) (f : H → ℂ) :
    orbitalValue m f x = (c : ℂ) * orbitalValue n f x := by
  let := m.rightInvariant x
  let := n.rightInvariant x
  let := m.haar x
  have hq : c • n.quotient x = (1 : ℝ≥0) • m.quotient x :=
    IsCompatible.smul_eq_smul (isClosed_centralizer _) (m.compatible x) (n.compatible x)
      (one_smul _ _).symm hc
  rw [one_smul] at hq
  change orbitalIntegral _ (m.quotient x) f = (c : ℂ) * orbitalIntegral _ (n.quotient x) f
  rw [← hq]
  change (∫ q, _ ∂(c • n.quotient x)) = (c : ℂ) * ∫ q, _ ∂(n.quotient x)
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

end Orbital

namespace SL2

open Global Endoscopy.EllipticSL2
open scoped CategoryTheory.MonObj

variable {F : Type} [Field F] [NumberField F] {p : ∀ E : Quadratics F, Presentation E}
  {I : TraceIndex p} {dg : AdelicVolume F (group F)}

private local instance : _root_.AlgebraicGeometry.IsAffine (group F).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of F)

/-- A conjugator determines the image of a matrix. -/
theorem Transports.unique {R : Type*} [CommRing R] {x y y' : SL(2, R)}
    {g : Matrix.GeneralLinearGroup (Fin 2) R} (h : Transports x y g) (h' : Transports x y' g) :
    y = y' :=
  Matrix.SpecialLinearGroup.toGL_injective (h.symm.trans h')

/-- The norm-one torus of a quadratic field is connected reductive. -/
theorem isConnectedReductive_torus (E : Quadratics F) :
    GroupScheme.IsConnectedReductive (schemeTorus (p E).d).toGrp := by
  let : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
  exact (GroupScheme.WeilGm.normOne_isTorus_of_finite_separable F
    (Extension (p E).d)).isConnectedReductive_of_fieldSplitting

omit [NumberField F] in
/-- `SL₂` is connected reductive. -/
theorem isConnectedReductive_group : GroupScheme.IsConnectedReductive (group F) :=
  (GroupScheme.SpecialLinear.isSimplyConnected (Fin 2) F).isSemisimple.isConnectedReductive

/-- Two identifications of the adelic torus with a centralizer that are both
induced by the same conjugator coincide. -/
theorem transported_ext {E : Quadratics F} {x : AdelicGroupPoints F (group F)}
    {g : Matrix.GeneralLinearGroup (Fin 2) (Adeles F)}
    (e e' : AdelicGroupPoints F (schemeTorus (p E).d).toGrp ≃ₜ*
      twistedCentralizer (MonoidHom.id _) x)
    (he : ∀ w, Transports
      (embed (algebraMap F (Adeles F) (p E).d)
        (affineTorusEquiv (p E).d (CommAlgCat.of F (Adeles F)) w))
      (coordinates F (Adeles F) (e w).val) g)
    (he' : ∀ w, Transports
      (embed (algebraMap F (Adeles F) (p E).d)
        (affineTorusEquiv (p E).d (CommAlgCat.of F (Adeles F)) w))
      (coordinates F (Adeles F) (e' w).val) g) :
    e = e' :=
  ContinuousMulEquiv.ext fun w =>
    Subtype.ext ((coordinates F (Adeles F)).injective ((he w).unique (he' w)))

variable {V W : TorusVolumes p} {M N : OrbitalData I dg}

/-- At each point of a fibre, transported centralizer measures differ by the
ratio of the torus covolumes. -/
theorem OrbitalData.centralizer_eq_smul
    (hM : M.Transported V) (hN : N.Transported W) (E : Quadratics F)
    (z : RegularPoints (p E).d) (x : adelicLocus F (group F) (I.cl (I.tr ⟨E, z⟩))) :
    ∃ c : ℝ≥0, (N.measures _).centralizer x = c • (M.measures _).centralizer x ∧
      (W E).covolume = c * (V E).covolume := by
  obtain ⟨⟨g, hg⟩, hMx⟩ := hM E z x
  obtain ⟨-, hNx⟩ := hN E z x
  obtain ⟨e, he, hMe⟩ := hMx g hg
  obtain ⟨e', he', hNe⟩ := hNx g hg
  obtain rfl := transported_ext e' e he' he
  let := (V E).affine
  let := (V E).finiteType
  let := (V E).haar
  let := (W E).haar
  have hc := isMulLeftInvariant_eq_smul (W E).full (V E).full
  have hpos := haarScalarFactor_pos_of_isHaarMeasure (W E).full (V E).full
  generalize haarScalarFactor (W E).full (V E).full = c at hc hpos
  refine ⟨c, ?_, ?_⟩
  · rw [hNe, hMe, hc, Measure.map_smul]
    exact e'.continuous.measurable.aemeasurable
  · refine ((adelicVolume F _ (isConnectedReductive_torus E)).2.2.1 (V E) (W E) _
      (NNReal.coe_pos.mpr hpos)).1 ?_
    rw [ENNReal.ofReal_coe_nnreal, ← ENNReal.smul_def]
    exact hc

/-- The covolume-weighted orbital value at a point is the same for both
transported data and at every conjugate point. -/
theorem OrbitalData.covolume_mul_orbitalValue
    (hM : M.Transported V) (hN : N.Transported W) (f : AdelicGroupPoints F (group F) → ℂ)
    (E : Quadratics F) (z : RegularPoints (p E).d)
    (x y : adelicLocus F (group F) (I.cl (I.tr ⟨E, z⟩))) (hxy : IsConj x.val y.val) :
    ((V E).covolume : ℂ) * orbitalValue (M.measures _) f x =
      ((W E).covolume : ℂ) * orbitalValue (N.measures _) f y := by
  obtain ⟨c, hc, hcov⟩ := OrbitalData.centralizer_eq_smul hM hN E z x
  let := dg.haar
  rw [orbitalValue_eq_smul (M.measures _) (N.measures _) x hc f,
    orbitalValue_of_isConj (N.measures _) (N.conjugate _) f hxy, hcov]
  push_cast
  ring

/-- The trace-volume-weighted orbital value is the same for both transported
data and at any two conjugate points of a fibre. -/
theorem OrbitalData.traceVolume_mul_orbitalValue
    (hM : M.Transported V) (hN : N.Transported W) (f : AdelicGroupPoints F (group F) → ℂ)
    (t : EllipticTrace F) (x y : adelicLocus F (group F) (I.cl t))
    (hxy : IsConj x.val y.val) :
    traceVolume I V t * orbitalValue (M.measures t) f x =
      traceVolume I W t * orbitalValue (N.measures t) f y := by
  have key : ∀ (v : TorusPoints p) (s : EllipticTrace F) (_ : I.tr v = s)
      (x y : adelicLocus F (group F) (I.cl s)), IsConj x.val y.val →
      ((V v.1).covolume : ℂ) * orbitalValue (M.measures s) f x =
        ((W v.1).covolume : ℂ) * orbitalValue (N.measures s) f y := by
    rintro ⟨E, z⟩ s rfl x y hxy
    exact OrbitalData.covolume_mul_orbitalValue hM hN f E z x y hxy
  exact key _ t (I.above t).property x y hxy

/-- The weighted orbital integral at an adelic class does not depend on the
transported data. -/
theorem OrbitalData.traceVolume_mul_value
    (hM : M.Transported V) (hN : N.Transported W) (f : AdelicGroupPoints F (group F) → ℂ)
    (t : EllipticTrace F) (a : AdelicClasses F (group F) (I.cl t)) :
    traceVolume I V t * M.value f t a = traceVolume I W t * N.value f t a :=
  OrbitalData.traceVolume_mul_orbitalValue hM hN f t _ _
    (ConjClasses.mk_eq_mk_iff_isConj.mp ((M.adelic t a).property.trans
      (N.adelic t a).property.symm))

/-- The weighted orbital integral at a rational class does not depend on the
transported data. -/
theorem OrbitalData.traceVolume_mul_diagonal
    (hM : M.Transported V) (hN : N.Transported W) (f : AdelicGroupPoints F (group F) → ℂ)
    (t : EllipticTrace F) (c : RationalClasses F (group F) (I.cl t)) :
    traceVolume I V t * M.diagonal f t c = traceVolume I W t * N.diagonal f t c :=
  OrbitalData.traceVolume_mul_orbitalValue hM hN f t _ _
    (MonoidHom.map_isConj (extendSection F (group F) (Adeles F))
      (ConjClasses.mk_eq_mk_iff_isConj.mp ((M.rational t c).property.trans
        (N.rational t c).property.symm)))

/-- The regular elliptic sum does not depend on the transported data. -/
theorem OrbitalData.elliptic_eq
    (hM : M.Transported V) (hN : N.Transported W) (f : AdelicGroupPoints F (group F) → ℂ) :
    M.elliptic f V = N.elliptic f W := by
  unfold OrbitalData.elliptic
  refine tsum_congr fun t => ?_
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun c => OrbitalData.traceVolume_mul_diagonal hM hN f t c

omit [NumberField F] in
/-- Volume data with covolume `1` on `SL₂` and `2` on every norm-one torus. -/
theorem exists_volumes [NumberField F] (p : ∀ E : Quadratics F, Presentation E) :
    ∃ (dg : AdelicVolume F (group F)) (V : TorusVolumes p),
      dg.covolume = 1 ∧ ∀ E, (V E).covolume = 2 := by
  obtain ⟨dg, hdg⟩ := (adelicVolume F (group F) isConnectedReductive_group).2.2.2 1 one_pos
  choose V hV using fun E : Quadratics F =>
    (adelicVolume F _ (isConnectedReductive_torus (p := p) E)).2.2.2 2 two_pos
  exact ⟨dg, V, hdg, hV⟩

/-- The measure statement holds once orbital data with transported centralizer
measures exist for all volumes. -/
theorem measuresStatement_of
    (htr : ∀ (F : Type) [Field F] [NumberField F] (p : ∀ E : Quadratics F, Presentation E)
      (I : TraceIndex p) (dg : AdelicVolume F (group F)) (V : TorusVolumes p),
      ∃ M : OrbitalData I dg, M.Transported V) :
    MeasuresStatement := by
  intro F _ _ p I
  refine ⟨exists_volumes p, fun dg => ⟨htr F p I dg, ?_⟩⟩
  intro V W M N hM hN f _ _
  exact ⟨OrbitalData.traceVolume_mul_value hM hN f,
    OrbitalData.elliptic_eq hM hN f⟩

end SL2

end Langlands.Stabilization.Elliptic
