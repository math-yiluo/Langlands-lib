import Langlands.Stabilization.Elliptic.RegularOrbitalData
import Langlands.Stabilization.Elliptic.AdelicVolumeTransport

/-! # Stable orbital integrals on a commutative group -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open Global Global.AdelicGroupPoints GroupScheme TraceFormula BaseChange
open scoped CategoryTheory.MonObj ENNReal NNReal TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace TorusOrbital

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- On a group scheme with commuting points every point centralizer is everything. -/
theorem pointCentralizer_eq_top
    (hc : ∀ (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ G.X), x * y = y * x)
    (x : SectionPoints F G) : G.pointCentralizer x = ⊤ := by
  ext T c
  rw [mem_pointCentralizer]
  simp only [SubgroupFunctor.top_carrier, Subgroup.mem_top, iff_true]
  exact hc T _ _

/-- The torus of a strongly regular representative of a group with commuting points is the
whole group. -/
theorem isIso_inclusion
    (hc : ∀ (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ G.X), x * y = y * x)
    (r : StrongRepresentative F G) : IsIso r.a.inclusion := by
  obtain ⟨hmono, hrange⟩ := r.centralizer
  rw [pointCentralizer_eq_top hc] at hrange
  have h1 : (𝟙 G.X : G.X ⟶ G.X) ∈ (SubgroupFunctor.range r.a.inclusion).carrier G.X := by
    rw [hrange]
    exact Subgroup.mem_top _
  obtain ⟨y, hy⟩ := (SubgroupFunctor.mem_range).mp h1
  have : IsSplitEpi r.a.inclusion.hom.hom := ⟨⟨y, hy⟩⟩
  have : IsIso r.a.inclusion.hom.hom := isIso_of_mono_of_isSplitEpi _
  have : IsIso ((Mon.forget (Over (Spec (CommRingCat.of F)))).map
      ((Grp.forget₂Mon (Over (Spec (CommRingCat.of F)))).map r.a.inclusion)) := this
  have : IsIso ((Grp.forget₂Mon (Over (Spec (CommRingCat.of F)))).map r.a.inclusion) :=
    isIso_of_reflects_iso _ (Mon.forget _)
  exact isIso_of_reflects_iso _ (Grp.forget₂Mon _)

/-- The inclusion of the torus of a representative, as an isomorphism of group schemes. -/
def inclusionIso
    (hc : ∀ (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ G.X), x * y = y * x)
    (r : StrongRepresentative F G) : r.a.torus.toGrp ≅ G :=
  haveI := isIso_inclusion hc r
  asIso r.a.inclusion

@[simp] theorem inclusionIso_hom
    (hc : ∀ (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ G.X), x * y = y * x)
    (r : StrongRepresentative F G) : (inclusionIso hc r).hom = r.a.inclusion := rfl

theorem conj_eq
    (hc : ∀ (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ G.X), x * y = y * x)
    {T : Over (Spec (CommRingCat.of F))} (g x : T ⟶ G.X) : g * x * g⁻¹ = x := by
  rw [hc T g x, mul_assoc, mul_inv_cancel, mul_one]

theorem conj_eq'
    (hc : ∀ (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ G.X), x * y = y * x)
    {T : Over (Spec (CommRingCat.of F))} (g x : T ⟶ G.X) : g⁻¹ * x * g = x := by
  rw [mul_assoc, hc T x g, ← mul_assoc, inv_mul_cancel, one_mul]

theorem mk_eq_mk_iff
    (hc : ∀ (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ G.X), x * y = y * x)
    {T : Over (Spec (CommRingCat.of F))} (x y : T ⟶ G.X) :
    ConjClasses.mk x = ConjClasses.mk y ↔ x = y := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  constructor
  · rintro ⟨c, hc'⟩
    rw [← hc', conj_eq hc]
  · rintro rfl
    exact ⟨1, by rw [one_mul, inv_one, mul_one]⟩

theorem fromAdeles_mk (y : AdelicGroupPoints F G) :
    fromAdeles F G (ConjClasses.mk y) = ConjClasses.mk (G.affinePointMap (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F)) y) := rfl

/-- The rational class of the representative, in the fibre of its own stable class. -/
def repClass (z : StrongClass F G) : RationalClasses F G ((InnerIdentification.refl G).image z) :=
  ⟨ConjClasses.mk z.rep.element, rfl⟩

theorem localize_repClass (z : StrongClass F G) :
    (localize F G _ (repClass z)).val = ConjClasses.mk (extendSection F G (Adeles F) z.rep.element) :=
  rfl

/-- Every point of the adelic locus of a stable class of a group with commuting points is the
adelic image of the rational representative. -/
theorem eq_extendSection
    (hc : ∀ (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ G.X), x * y = y * x)
    [IsAffine G.X.left] (z : StrongClass F G)
    (y : adelicLocus F G ((InnerIdentification.refl G).image z)) :
    y.val = extendSection F G (Adeles F) z.rep.element := by
  have hy : fromAdeles F G (ConjClasses.mk y.val) =
      fromAdeles F G (ConjClasses.mk (extendSection F G (Adeles F) z.rep.element)) := by
    rw [← localize_repClass z, (localize F G _ (repClass z)).property]
    exact y.property
  rw [fromAdeles_mk, fromAdeles_mk, mk_eq_mk_iff hc] at hy
  exact CocharacterDatum.affineMap_injective (G := G)
    (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F)
    (Algebra.TensorProduct.includeLeft_injective (algebraMap F (AlgebraicClosure F)).injective) hy

/-- On a group with commuting points the adelic classes in a stable class form a single class,
the localization of the rational representative. -/
abbrev uniqueClasses
    (hc : ∀ (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ G.X), x * y = y * x)
    [IsAffine G.X.left] (z : StrongClass F G) :
    Unique (AdelicClasses F G ((InnerIdentification.refl G).image z)) where
  default := localize F G _ (repClass z)
  uniq a := by
    obtain ⟨y, hy⟩ := a.val.exists_rep
    apply Subtype.ext
    have hy' : y = extendSection F G (Adeles F) z.rep.element :=
      eq_extendSection hc z ⟨y, by
        change fromAdeles F G (ConjClasses.mk y) = _
        rw [hy]
        exact a.property⟩
    rw [← hy, localize_repClass, hy']

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

/-- On a group with commuting points an orbital integral is the value at the point times the
total mass of the quotient measure. -/
theorem orbitalValue_eq
    (hc : ∀ (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ G.X), x * y = y * x)
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {dg : Measure (AdelicGroupPoints F G)} {S : Set (AdelicGroupPoints F G)}
    (μs : RegularOrbitalMeasures (MonoidHom.id _) dg S) (f : AdelicGroupPoints F G → ℂ) (x : S) :
    orbitalValue μs f x = ((μs.quotient x).real Set.univ : ℂ) * f x.val := by
  have h : twistedOrbitFunction (MonoidHom.id (AdelicGroupPoints F G)) x.val f =
      fun _ => f x.val := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      rw [twistedOrbitFunction_mk]
      simp only [MonoidHom.id_apply]
      rw [conj_eq' hc]
  unfold orbitalValue orbitalIntegral twistedOrbitalIntegral
  rw [h, integral_const, Complex.real_smul]

/-- The centralizer measure carried from the torus is the image of the torus measure under the
inclusion of the torus. -/
theorem carried_val
    (hc : ∀ (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ G.X), x * y = y * x)
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (z : StrongClass F G)
    (x : adelicLocus F G ((InnerIdentification.refl G).image z))
    (g : OverAdeles F G)
    (φ : AdelicGroupPoints F z.rep.a.torus.toGrp ≃ₜ*
      (twistedCentralizer (MonoidHom.id _) x.val))
    (hφ : ∀ t, g * TensorGaloisPoint.extend F (AlgebraicClosure F) (Adeles F) G (φ t).val * g⁻¹ =
      (InnerIdentification.refl G).torusMap z t)
    (t : AdelicGroupPoints F z.rep.a.torus.toGrp) :
    ((φ t : twistedCentralizer (MonoidHom.id _) x.val) : AdelicGroupPoints F G) =
      AdelicVolumeTransport.adelicIso (inclusionIso hc z.rep) t := by
  apply TensorGaloisPoint.extend_injective F (AlgebraicClosure F) (Adeles F) G
  have h := hφ t
  rw [conj_eq hc] at h
  rw [h]
  simp only [InnerIdentification.torusMap, AdelicVolumeTransport.adelicIso_apply, inclusionIso_hom,
    map_apply, GroupScheme.affinePointsTarget_apply, TensorGaloisPoint.extend,
    Lie.affineMap_apply, MonoidHom.coe_comp, Function.comp_apply, InnerIdentification.refl,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulEquiv.refl_apply]
  rw [Lie.affineMap_apply, Category.assoc]

/-- The quotient measure at a point of the locus has total mass equal to the ratio of the
ambient covolume to the torus covolume. -/
theorem covolume_eq
    (hc : ∀ (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ G.X), x * y = y * x)
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (m : RegularOrbitalData (InnerIdentification.refl G)) (z : StrongClass F G)
    (x : adelicLocus F G ((InnerIdentification.refl G).image z)) :
    m.dg.covolume = ((m.measures z).quotient x).real Set.univ * (m.dt z).covolume := by
  have := (m.dt z).affine
  have := (m.dt z).finiteType
  have := m.dg.haar
  set j := inclusionIso hc z.rep
  obtain ⟨g, φ, -, hφ, hdc⟩ := m.carried z x
  have hφv := carried_val hc z x g φ hφ
  set mu := (m.dt z).full.map (AdelicVolumeTransport.adelicIso j) with hmudef
  have : mu.IsHaarMeasure := (AdelicVolumeTransport.transport (m.dt z) j).haar
  have := (m.dt z).haar
  set nu := (m.measures z).quotient x
  have hint : ∀ f : AdelicGroupPoints F G → ℂ, Continuous f → HasCompactSupport f →
      ∫ y, f y ∂m.dg.full = (nu.real Set.univ : ℂ) * ∫ y, f y ∂mu := by
    intro f hf hfc
    have := (m.measures z).rightInvariant x
    have hcomp := (m.measures z).compatible x
    rw [← hcomp.integral_formula f hf hfc]
    have hC : ∫ k : twistedCentralizer (MonoidHom.id _) x.val, f k.val
        ∂(m.measures z).centralizer x = ∫ y, f y ∂mu := by
      have hφm : Measurable φ := φ.continuous.measurable
      have hjm : Measurable (AdelicVolumeTransport.adelicIso (F := F) j) :=
        (AdelicVolumeTransport.adelicIso j).continuous.measurable
      rw [hdc, integral_map (f := fun k : twistedCentralizer (MonoidHom.id _) x.val => f k.val)
        hφm.aemeasurable (hf.comp continuous_subtype_val).aestronglyMeasurable, hmudef,
        integral_map hjm.aemeasurable hf.aestronglyMeasurable]
      simp only [hφv]
      rfl
    have hq : QuotientIntegration.quotientAverage _ ((m.measures z).centralizer x) f =
        fun _ => ∫ y, f y ∂mu := by
      funext q
      induction q using Quotient.inductionOn with
      | h g =>
        rw [QuotientIntegration.quotientAverage_mk]
        have hg : g ∈ twistedCentralizer (MonoidHom.id _) x.val := conj_eq' hc g x.val
        rw [← hC]
        exact integral_mul_right_eq_self
          (fun k : twistedCentralizer (MonoidHom.id _) x.val => f k.val) ⟨g, hg⟩
    rw [hq, integral_const, Complex.real_smul]
  obtain ⟨g0, hg0c, hg0n, hg01⟩ := exists_continuous_nonneg_pos (1 : AdelicGroupPoints F G)
  have hκ := Measure.haarScalarFactor_eq_integral_div_of_continuous_nonneg_pos m.dg.full mu
    ⟨hg0c, hg0n, hg01⟩
  have hpos : 0 < ∫ y, g0 y ∂mu :=
    g0.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hg0c hg0n hg01
  have hreal : ∫ y, g0 y ∂m.dg.full = nu.real Set.univ * ∫ y, g0 y ∂mu := by
    have h := hint (fun y => (g0 y : ℂ)) (Complex.continuous_ofReal.comp g0.continuous)
      (hg0c.comp_left Complex.ofReal_zero)
    rw [integral_complex_ofReal, integral_complex_ofReal] at h
    exact_mod_cast h
  have hκ' : (Measure.haarScalarFactor m.dg.full mu : ℝ) = nu.real Set.univ := by
    rw [hκ, hreal, mul_div_assoc, div_self hpos.ne', mul_one]
  have hu := Measure.isMulLeftInvariant_eq_smul m.dg.full mu
  have hfull : m.dg.full = ((Measure.haarScalarFactor m.dg.full mu : ℝ≥0) : ℝ≥0∞) •
      (m.dt z).full.map (AdelicVolumeTransport.adelicIso j) := by
    rw [Measure.coe_nnreal_smul]
    exact hu
  rw [AdelicVolumeTransport.covolume_eq_of_full_eq (m.dt z) m.dg j _ hfull, ENNReal.coe_toReal,
    hκ']

/-- **Stable orbital integrals on a group with commuting points.** For the identity twisting,
the stable orbital integral of a stable class is the ambient covolume times the value at the
rational representative, divided by the dual torus invariant. -/
theorem stableOrbital_eq
    (hc : ∀ (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ G.X), x * y = y * x)
    (m : RegularOrbitalData (InnerIdentification.refl G)) (f : AdelicGroupPoints F G → ℂ)
    (z : StrongClass F G) :
    m.stableOrbital f z = (m.dg.covolume : ℂ) * f (extendSection F G (Adeles F) z.rep.element) /
      (Coefficient.tauOne (torusAction z.rep.a) (torusAction_open z.rep.a) : ℂ) := by
  have := m.affine
  have := m.finiteType
  let _ := uniqueClasses hc z
  unfold RegularOrbitalData.stableOrbital
  rw [finsum_unique]
  unfold RegularOrbitalData.normalized RegularOrbitalData.orbital
  set y := adelicPoint F G _ (m.adelic z) default
  rw [orbitalValue_eq hc, show f y.val = f (extendSection F G (Adeles F) z.rep.element) from
    congrArg f (eq_extendSection hc z y), covolume_eq hc m z y]
  push_cast
  ring

end TorusOrbital

end Langlands.Stabilization.Elliptic
