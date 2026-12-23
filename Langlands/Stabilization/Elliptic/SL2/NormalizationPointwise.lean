import Langlands.Stabilization.Elliptic.SL2.Normalization
import Langlands.Stabilization.Elliptic.SL2.DualProof
import Langlands.Stabilization.Elliptic.SL2.ComparisonProof
import Langlands.Stabilization.Elliptic.SL2.DeterminantProof
import Langlands.Stabilization.Elliptic.SL2.RealizationProof
import Langlands.Global.AdelicWeilPointTransport
import Langlands.Global.AdelicNormOneQuotientIso
import Langlands.Stabilization.Elliptic.AdelicVolumeTransport
import Langlands.Stabilization.Elliptic.AdelicVolumeProof
import Langlands.Stabilization.Elliptic.RegularOrbitFiniteness
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.BaseChange.TwistedOrbitalConjugation
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.GroupScheme.Reductive.SpecialLinear

/-! # Comparison of orbital normalizations for SL₂ at a single point

Conjugation of `SL₂` by a rational invertible matrix as an endomorphism of group schemes, the
rational isomorphism from a norm-one torus to the centralizing torus of a strong representative
carried by such a conjugation, the agreement of the two resulting identifications of the adelic
torus with an adelic centralizer, and the resulting pointwise equality of covolume times orbital
integral in the carried and in the transported normalization. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Global BaseChange Endoscopy.EllipticSL2 MeasureTheory TraceFormula QuotientIntegration
open Coefficient GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

namespace NormalizationProof

local instance (F : Type) [Field F] : _root_.AlgebraicGeometry.IsAffine (group F).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of F)

section Orbits

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] {dg : Measure H} {S : Set H}

/-- For the identity twist the compatible quotient measure is forced by the
centralizer measure, so conjugate points give the same orbital integral. -/
theorem orbitalValue_eq_of_isConj [T2Space H] [LocallyCompactSpace H] [dg.IsHaarMeasure]
    (m : RegularOrbitalMeasures (MonoidHom.id H) dg S) (hm : CentralizerMeasuresConjugate m)
    (f : H → ℂ) (x y : S) (hxy : ConjClasses.mk x.val = ConjClasses.mk y.val) :
    orbitalValue m f x = orbitalValue m f y := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxy)
  have hy : twistedConj (MonoidHom.id H) g⁻¹ x.val = y.val := by
    simpa only [twistedConj, MonoidHom.id_apply, inv_inv] using hg
  have hS : twistedConj (MonoidHom.id H) g⁻¹ x.val ∈ S := hy.symm ▸ y.property
  let t : S := ⟨_, hS⟩
  let := m.rightInvariant x
  let := m.rightInvariant t
  let := m.haar t
  have hmap := isCompatible_map_twistedConj (MonoidHom.id H) x.val g⁻¹
    (m.centralizer x) (m.centralizer t) dg (hm x g⁻¹ hS) (m.quotient x) (m.compatible x)
  have hq := IsCompatible.unique (isClosed_twistedCentralizer (MonoidHom.id H) continuous_id t.val)
    (m.compatible t) hmap
  rw [show y = t from Subtype.ext hy.symm, orbitalValue, orbitalValue, hq]
  exact (twistedOrbitalIntegral_map_conj (MonoidHom.id H) x.val g⁻¹ (m.quotient x) f).2.symm

/-- A nonzero orbital integral forces the orbit to meet the support of the test. -/
theorem exists_conj_mem_support (m : RegularOrbitalMeasures (MonoidHom.id H) dg S)
    (f : H → ℂ) (x : S) (h : orbitalValue m f x ≠ 0) :
    ∃ g : H, g⁻¹ * x.val * g ∈ Function.support f := by
  by_contra hc
  push Not at hc
  apply h
  have hz : twistedOrbitFunction (MonoidHom.id H) x.val f = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      have hg := hc g
      rw [Function.notMem_support] at hg
      exact hg
  simp only [orbitalValue, orbitalIntegral, twistedOrbitalIntegral, hz, Pi.zero_apply,
    integral_zero]

/-- Scaling the centralizer measure at a point scales the compatible quotient
measure inversely, hence the orbital integral. -/
theorem orbitalValue_smul [T2Space H] [LocallyCompactSpace H]
    (m₁ m₂ : RegularOrbitalMeasures (MonoidHom.id H) dg S) (f : H → ℂ) (x : S) (c : NNReal)
    (h : m₁.centralizer x = c • m₂.centralizer x) :
    orbitalValue m₂ f x = (c : ℂ) * orbitalValue m₁ f x := by
  let := m₁.rightInvariant x
  let := m₂.rightInvariant x
  let := m₂.haar x
  have hq := IsCompatible.smul_eq_smul
    (isClosed_twistedCentralizer (MonoidHom.id H) continuous_id x.val)
    (m₂.compatible x) (m₁.compatible x) (a := 1) (b := c) (one_smul _ _).symm h
  rw [one_smul] at hq
  simp only [orbitalValue, orbitalIntegral]
  rw [← hq, twistedOrbitalIntegral_smul_measure, Complex.real_smul]

/-- `orbitalValue_smul` for orbital measures on two equal loci. -/
theorem orbitalValue_smul_of_eq [T2Space H] [LocallyCompactSpace H] {S₁ S₂ : Set H}
    (hS : S₂ = S₁) (m₁ : RegularOrbitalMeasures (MonoidHom.id H) dg S₁)
    (m₂ : RegularOrbitalMeasures (MonoidHom.id H) dg S₂) (f : H → ℂ) (x : S₂) (hx : x.val ∈ S₁)
    (c : NNReal) (h : m₁.centralizer ⟨x.val, hx⟩ = c • m₂.centralizer x) :
    orbitalValue m₂ f x = (c : ℂ) * orbitalValue m₁ f ⟨x.val, hx⟩ := by
  subst hS
  exact orbitalValue_smul m₁ m₂ f x c h

end Orbits

/-- Two Haar measures on the adelic points of an affine group of finite type
differ by a positive scalar. -/
theorem exists_haar_eq_smul {F : Type} [Field F] [NumberField F]
    {T : GroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom]
    (ρ₁ ρ₂ : Measure (AdelicGroupPoints F T)) [ρ₁.IsHaarMeasure] [ρ₂.IsHaarMeasure] :
    ∃ c : NNReal, c ≠ 0 ∧ ρ₁ = c • ρ₂ :=
  ⟨Measure.haarScalarFactor ρ₁ ρ₂, (Measure.haarScalarFactor_pos_of_isHaarMeasure ρ₁ ρ₂).ne',
    Measure.isMulLeftInvariant_eq_smul ρ₁ ρ₂⟩

variable {F : Type} [Field F] [NumberField F] {p : ∀ E : Quadratics F, Presentation E}

/-- In the trivial inner twisting the image of a strongly regular class is the class. -/
theorem refl_image (z : StrongClass F (group F)) :
    (InnerIdentification.refl (group F)).image z = z.geometric :=
  z.property.choose_spec

omit [NumberField F] in
/-- The point of a trace chosen by the trace index lies over the trace. -/
theorem cl_above (I : TraceIndex p) (t : EllipticTrace F) :
    I.cl t = geometric (I.above t).val.2.val := by
  have h := I.cl_spec (I.above t).val.1 (I.above t).val.2
  rw [show (⟨(I.above t).val.1, (I.above t).val.2⟩ : TorusPoints p) = (I.above t).val from rfl,
    (I.above t).property] at h
  exact h

/-- The relative Tamagawa invariant of the torus of a strongly regular
representative of the class of a nonsplit torus point is `2`. -/
theorem tauOne_eq_two (hS : StrongIndexStatement) (I : TraceIndex p) (E : Quadratics F)
    (z : RegularPoints (p E).d) (r : StrongRepresentative F (group F))
    (hr : r.stable = geometric z.val) :
    tauOne (torusAction r.a) (torusAction_open r.a) = 2 := by
  have : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
  obtain ⟨-, hsc, hT⟩ := hS F p I
  obtain ⟨⟨ht⟩, -⟩ := hT E z r hr
  have hiso : IsIso r.a.scToTorus := (hsc r.a).2
  obtain ⟨-, -, -, hbij, hcard, hsign⟩ := normOne_kottwitzGroup F (p E).d r.a ht hiso
  obtain ⟨w, -, -, hw, -, -⟩ := hsign (ComparisonProof.embedding (p E))
  have hsc' : ComparisonProof.IsSign E.val.fixingSubgroup (scAction r.a) :=
    ComparisonProof.isSign_of_coordinate _ w fun σ x =>
      ⟨fun hσ => (hw σ x).1 ((ComparisonProof.comp_embedding_eq_iff (p E) σ).2 hσ),
        fun hσ => (hw σ x).2 fun h => hσ ((ComparisonProof.comp_embedding_eq_iff (p E) σ).1 h)⟩
  have hscker : (scAction r.a).ker = E.val.fixingSubgroup :=
    ComparisonProof.IsSign.ker_eq _ hsc' (ComparisonProof.symm_one_ne_neg w)
  have htker : (torusAction r.a).ker = E.val.fixingSubgroup :=
    (ComparisonProof.torusAction_ker r.a).trans hscker
  have : Module.Finite ℤ (r.a.lattice (AlgebraicClosure F)) :=
    (isSplitTorus_baseChange_of_isSepClosure r.a.torus r.a.isMaximal.1).finite_cocharacterLattice
  have hc2 : Nat.card (fixedDual (torusAction r.a)) = 2 := by
    rw [Nat.card_eq_of_bijective _ hbij, hcard]
  have : Finite (fixedDual (torusAction r.a)) :=
    Nat.finite_of_card_ne_zero (by rw [hc2]; norm_num)
  unfold tauOne
  rw [ComparisonProof.card_components_of_finite, hc2,
    SL2CoefficientProof.kerOne_card_eq_one (torusAction r.a)
      (torusAction_open r.a) (SL2CoefficientProof.isCyclic_of_ker E.val E.property _ htker)]
  norm_num

/-- The geometric class of a representative of a strong class indexed by a trace. -/
theorem rep_stable (I : TraceIndex p) (e : EllipticTrace F ≃ StrongClass F (group F))
    (he : ∀ t, (e t).geometric = I.cl t) (t : EllipticTrace F) :
    (e t).rep.stable = geometric (I.above t).val.2.val :=
  ((e t).property.choose_spec.trans (he t)).trans (cl_above I t)

section Conjugation

variable {R : Type*} [CommRing R]

/-- Conjugation of determinant-one matrices by an invertible matrix. -/
def conjSL (h : Matrix.GeneralLinearGroup (Fin 2) R) :
    Matrix.SpecialLinearGroup (Fin 2) R →* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun g := ⟨(h : Matrix (Fin 2) (Fin 2) R) * g * ((h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R), by
    rw [Matrix.det_mul, Matrix.det_mul, g.property, mul_one, ← Matrix.det_mul, Units.mul_inv,
      Matrix.det_one]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [Matrix.mul_assoc])

theorem toGL_conjSL (h : Matrix.GeneralLinearGroup (Fin 2) R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    Matrix.SpecialLinearGroup.toGL (conjSL h g) = h * Matrix.SpecialLinearGroup.toGL g * h⁻¹ :=
  Units.ext rfl

/-- Invertible matrices over the base, extended to an algebra. -/
abbrev glMap {S : Type*} [CommRing S] (φ : R →+* S) :
    Matrix.GeneralLinearGroup (Fin 2) R →* Matrix.GeneralLinearGroup (Fin 2) S :=
  Units.map φ.mapMatrix.toMonoidHom

theorem map_conjSL {S : Type*} [CommRing S] (φ : R →+* S) (h : Matrix.GeneralLinearGroup (Fin 2) R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    Matrix.SpecialLinearGroup.map φ (conjSL h g) =
      conjSL (glMap φ h) (Matrix.SpecialLinearGroup.map φ g) := by
  apply Subtype.ext
  change φ.mapMatrix (_ * _ * _) = _
  simp only [map_mul]
  rfl

theorem conjSL_conjSL (h k : Matrix.GeneralLinearGroup (Fin 2) R)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) : conjSL h (conjSL k g) = conjSL (h * k) g := by
  apply Subtype.ext
  change (h : Matrix (Fin 2) (Fin 2) R) * (k * g * ((k⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R)) * ((h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) = ((h * k : Matrix.GeneralLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) * g * (((h * k)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R)
  simp [Matrix.mul_assoc, mul_inv_rev]

theorem conjSL_one (g : Matrix.SpecialLinearGroup (Fin 2) R) : conjSL 1 g = g := by
  apply Subtype.ext
  change ((1 : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * g *
    (((1 : Matrix.GeneralLinearGroup (Fin 2) R)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) = g
  simp

end Conjugation

variable (F) in
/-- Conjugation by a rational invertible matrix as a natural transformation of
determinant-one matrices. -/
def conjTrans (h : Matrix.GeneralLinearGroup (Fin 2) F) :
    GroupScheme.SpecialLinear.functor (Fin 2) (CommRingCat.of F) ⟶
      GroupScheme.SpecialLinear.functor (Fin 2) (CommRingCat.of F) where
  app S := GrpCat.ofHom (conjSL (glMap (algebraMap F S) h))
  naturality S T f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    change conjSL (glMap (algebraMap F T) h) (Matrix.SpecialLinearGroup.map f.hom.toRingHom g) =
      Matrix.SpecialLinearGroup.map f.hom.toRingHom (conjSL (glMap (algebraMap F S) h) g)
    rw [map_conjSL]
    exact congrArg (fun k => conjSL k _) (Units.ext (by
      ext i j
      exact (f.hom.commutes _).symm))

variable (F) in
/-- Conjugation by a rational invertible matrix as an endomorphism of `SL₂`. -/
def conjHom (h : Matrix.GeneralLinearGroup (Fin 2) F) : group F ⟶ group F :=
  Corepresented.groupSchemeMap (GroupScheme.SpecialLinear.corepresentableBy (Fin 2) (CommRingCat.of F))
    (GroupScheme.SpecialLinear.corepresentableBy (Fin 2) (CommRingCat.of F)) (conjTrans F h)

omit [NumberField F] in
theorem coordinates_conjHom (h : Matrix.GeneralLinearGroup (Fin 2) F) (A : Type) [CommRing A]
    [Algebra F A] (x : (group F).affinePoints (CommAlgCat.of F A)) :
    coordinates F A (x ≫ (conjHom F h).hom.hom) =
      conjSL (glMap (algebraMap F A) h) (coordinates F A x) :=
  Corepresented.groupSchemeMap_affinePoints _ _ _ x

omit [NumberField F] in
theorem conjHom_comp (h k : Matrix.GeneralLinearGroup (Fin 2) F) :
    conjHom F h ≫ conjHom F k = conjHom F (k * h) := by
  apply Corepresented.hom_ext_affinePoints
  intro S x
  rw [Grp.comp_hom_hom, ← Category.assoc]
  change coordinates F S _ = coordinates F S _
  rw [coordinates_conjHom, coordinates_conjHom, coordinates_conjHom, conjSL_conjSL, map_mul]

omit [NumberField F] in
theorem conjHom_one : conjHom F 1 = 𝟙 (group F) := by
  apply Corepresented.hom_ext_affinePoints
  intro S x
  change coordinates F S _ = coordinates F S _
  rw [coordinates_conjHom, map_one, conjSL_one]
  rfl

open MonoidalCategory in
/-- A homomorphism carries the centralizer of a section into the centralizer of its image. -/
theorem range_comp_le_pointCentralizer {S : Scheme} {H G G' : GroupScheme S} (i : H ⟶ G)
    (α : G ⟶ G') (x : 𝟙_ (Over S) ⟶ G.X) (hi : SubgroupFunctor.range i ≤ G.pointCentralizer x) :
    SubgroupFunctor.range (i ≫ α) ≤ G'.pointCentralizer (x ≫ α.hom.hom) := by
  rw [SubgroupFunctor.le_def] at hi ⊢
  intro T c hc
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hc
  have hy := hi T (SubgroupFunctor.mem_range.2 ⟨y, rfl⟩)
  rw [GroupScheme.mem_pointCentralizer] at hy ⊢
  rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc, ← MonObj.mul_comp,
    ← MonObj.mul_comp, hy]

omit [NumberField F] in
theorem rationalCoordinates_conjHom (h : Matrix.GeneralLinearGroup (Fin 2) F)
    (s : SectionPoints F (group F)) :
    rationalCoordinates (s ≫ (conjHom F h).hom.hom) = conjSL h (rationalCoordinates s) := by
  have hs : extendSection F (group F) F (s ≫ (conjHom F h).hom.hom) =
      extendSection F (group F) F s ≫ (conjHom F h).hom.hom := by
    change CartesianMonoidalCategory.toUnit _ ≫ (s ≫ _) =
      (CartesianMonoidalCategory.toUnit _ ≫ s) ≫ _
    rw [Category.assoc]
  rw [rationalCoordinates_apply, rationalCoordinates_apply, hs, coordinates_conjHom]
  exact congrArg (fun k => conjSL k _) (Units.ext (by ext i j; rfl))

omit [NumberField F] in
theorem rationalCoordinates_rationalSection {d : F} (z : Torus d) :
    rationalCoordinates (rationalSection d z) = embed d z := by
  rw [rationalCoordinates_apply, coordinates_extendSection_rationalSection d z F]
  exact Subtype.ext (by ext i j; rfl)

omit [NumberField F] in
theorem rationalSection_conjHom {d : F} (z : Torus d) (h : Matrix.GeneralLinearGroup (Fin 2) F)
    (x : SectionPoints F (group F))
    (hx : h * Matrix.SpecialLinearGroup.toGL (embed d z) * h⁻¹ =
      Matrix.SpecialLinearGroup.toGL (rationalCoordinates x)) :
    rationalSection d z ≫ (conjHom F h).hom.hom = x := by
  apply rationalCoordinates.injective
  rw [rationalCoordinates_conjHom, rationalCoordinates_rationalSection]
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [toGL_conjSL, hx]

omit [NumberField F] in
theorem comp_conjHom_inv (x y : SectionPoints F (group F)) (h : Matrix.GeneralLinearGroup (Fin 2) F)
    (hh : x ≫ (conjHom F h).hom.hom = y) : y ≫ (conjHom F h⁻¹).hom.hom = x := by
  rw [← hh, Category.assoc, ← Grp.comp_hom_hom, conjHom_comp, inv_mul_cancel, conjHom_one]
  exact Category.comp_id x

section Torus

variable {d : F} [Fact (¬ IsSquare d)]

/-- A rational section in the geometric class of a regular point of the torus is the image of
the corresponding section of the torus under a rational conjugation. -/
theorem exists_conjHom (z : Torus d) (hz : z.val.val.im ≠ 0) (x : SectionPoints F (group F))
    (hx : ConjClasses.mk (extendSection F (group F) (AlgebraicClosure F) x) = geometric z) :
    ∃ h : Matrix.GeneralLinearGroup (Fin 2) F, rationalSection d z ≫ (conjHom F h).hom.hom = x := by
  obtain ⟨h, hh⟩ := ((Endoscopy.EllipticSL2.conjugacy.{0, 0} F d z hz).2.1
    (rationalCoordinates x)).1 ((rational_fibre_iff z hz x).1 hx)
  exact ⟨h, rationalSection_conjHom z h x hh⟩

variable (z : Torus d) (hz : z.val.val.im ≠ 0) (r : StrongRepresentative F (group F))
  (h : Matrix.GeneralLinearGroup (Fin 2) F) (hh : rationalSection d z ≫ (conjHom F h).hom.hom = r.element)

omit [NumberField F] [Fact (¬ IsSquare d)] in
/-- The torus homomorphism carried by a rational conjugation. -/
def torusHom : (schemeTorus d).toGrp ⟶ r.a.torus.toGrp :=
  r.centralizer.liftOfLE (schemeEmbed d ≫ conjHom F h) (by
    have := range_comp_le_pointCentralizer (schemeEmbed d) (conjHom F h) _
      (range_schemeEmbed d z hz).le
    rwa [hh] at this)

omit [NumberField F] [Fact (¬ IsSquare d)] in
theorem torusHom_comp : torusHom z hz r h hh ≫ r.a.inclusion = schemeEmbed d ≫ conjHom F h :=
  SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _

omit [NumberField F] [Fact (¬ IsSquare d)] in
/-- The inverse torus homomorphism. -/
def torusInv : r.a.torus.toGrp ⟶ (schemeTorus d).toGrp :=
  SubgroupFunctor.IsRepresentedBy.liftOfLE
    (⟨mono_schemeEmbed d, range_schemeEmbed d z hz⟩ :
      ((group F).pointCentralizer (rationalSection d z)).IsRepresentedBy (schemeEmbed d))
    (r.a.inclusion ≫ conjHom F h⁻¹) (by
    have := range_comp_le_pointCentralizer r.a.inclusion (conjHom F h⁻¹) _ r.centralizer.2.le
    rwa [show rationalPoints.map r.a.inclusion r.t ≫ (conjHom F h⁻¹).hom.hom =
      rationalSection d z from comp_conjHom_inv _ _ h hh] at this)

omit [NumberField F] [Fact (¬ IsSquare d)] in
theorem torusInv_comp : torusInv z hz r h hh ≫ schemeEmbed d = r.a.inclusion ≫ conjHom F h⁻¹ :=
  SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _

omit [NumberField F] [Fact (¬ IsSquare d)] in
/-- The rational isomorphism of tori carried by a rational conjugation. -/
def torusIso : (schemeTorus d).toGrp ≅ r.a.torus.toGrp where
  hom := torusHom z hz r h hh
  inv := torusInv z hz r h hh
  hom_inv_id := by
    apply Grp.hom_ext
    have : Mono (schemeEmbed d).hom.hom := mono_schemeEmbed d
    rw [← cancel_mono (schemeEmbed d).hom.hom, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom,
      Category.assoc, torusInv_comp, ← Category.assoc, torusHom_comp, Category.assoc,
      conjHom_comp, inv_mul_cancel, conjHom_one, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply Grp.hom_ext
    have : Mono r.a.inclusion.hom.hom := r.centralizer.1
    rw [← cancel_mono r.a.inclusion.hom.hom, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom,
      Category.assoc, torusHom_comp, ← Category.assoc, torusInv_comp, Category.assoc,
      conjHom_comp, mul_inv_cancel, conjHom_one, Category.comp_id, Category.id_comp]

end Torus

section Algebra

/-- A matrix commuting with `!![c₁, c₂; d c₂, c₁]`, where `c₂` is a unit, commutes with every
matrix of the same shape. -/
theorem commute_shape {R : Type*} [CommRing R] (d : R) (U : Matrix (Fin 2) (Fin 2) R)
    (c₁ c₂ a b : R) (hc : IsUnit c₂)
    (h : U * !![c₁, c₂; d * c₂, c₁] = !![c₁, c₂; d * c₂, c₁] * U) :
    U * !![a, b; d * b, a] = !![a, b; d * b, a] * U := by
  have h₀₀ := congrFun (congrFun h 0) 0
  have h₀₁ := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    at h₀₀ h₀₁
  have hr : U 1 0 = d * U 0 1 := hc.mul_left_cancel (by linear_combination (-1 : R) * h₀₀)
  have hp : U 0 0 = U 1 1 := hc.mul_left_cancel (by linear_combination h₀₁)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · linear_combination (-b) * hr
  · linear_combination b * hp
  · linear_combination (-(d * b)) * hp
  · linear_combination b * hr

/-- Commutation with a regular point of the norm-one torus forces commutation with every
point of the torus, in invertible matrices. -/
theorem commute_of_shape {R : Type*} [CommRing R] (d : R) (u : Matrix.GeneralLinearGroup (Fin 2) R)
    (M N : Matrix.SpecialLinearGroup (Fin 2) R) (c₁ c₂ a b : R)
    (hM : (M : Matrix (Fin 2) (Fin 2) R) = !![c₁, c₂; d * c₂, c₁])
    (hN : (N : Matrix (Fin 2) (Fin 2) R) = !![a, b; d * b, a]) (hc : IsUnit c₂)
    (h : u * Matrix.SpecialLinearGroup.toGL M = Matrix.SpecialLinearGroup.toGL M * u) :
    u * Matrix.SpecialLinearGroup.toGL N = Matrix.SpecialLinearGroup.toGL N * u := by
  apply Units.ext
  have h' := congrArg Units.val h
  simp only [Units.val_mul, Matrix.SpecialLinearGroup.coe_GL_coe_matrix] at h' ⊢
  rw [hM] at h'
  rw [hN]
  exact commute_shape d u.val c₁ c₂ a b hc h'

/-- The conjugation identity behind the comparison of centralizer identifications. -/
theorem conj_crux {Γ : Type*} [Group Γ] (G g h base X Y E : Γ)
    (h1 : G * X * G⁻¹ = Y) (h0 : g * base * g⁻¹ = X) (hh : h * base * h⁻¹ = Y)
    (hcomm : ∀ u : Γ, u * base = base * u → u * E = E * u) :
    G⁻¹ * (h * E * h⁻¹) * G = g * E * g⁻¹ := by
  have key : G * (g * base * g⁻¹) * G⁻¹ = h * base * h⁻¹ := by rw [h0, h1, hh]
  have hu : (h⁻¹ * G * g) * base = base * (h⁻¹ * G * g) := by
    calc (h⁻¹ * G * g) * base = h⁻¹ * (G * (g * base * g⁻¹) * G⁻¹) * (G * g) := by group
      _ = h⁻¹ * (h * base * h⁻¹) * (G * g) := by rw [key]
      _ = base * (h⁻¹ * G * g) := by group
  have hE := hcomm _ hu
  calc G⁻¹ * (h * E * h⁻¹) * G
      = G⁻¹ * h * (E * (h⁻¹ * G * g)) * (h⁻¹ * G * g)⁻¹ * h⁻¹ * G := by group
    _ = G⁻¹ * h * ((h⁻¹ * G * g) * E) * (h⁻¹ * G * g)⁻¹ * h⁻¹ * G := by rw [hE]
    _ = g * E * g⁻¹ := by group

theorem glMap_toGL {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix.SpecialLinearGroup (Fin 2) R) :
    glMap φ (Matrix.SpecialLinearGroup.toGL M) =
      Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map φ M) :=
  Units.ext rfl

end Algebra

section Comparison

open scoped TensorProduct

omit [NumberField F] in
theorem map_algebraMap_comp {A B : Type} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    (f : A →ₐ[F] B) (M : Matrix.SpecialLinearGroup (Fin 2) F) :
    Matrix.SpecialLinearGroup.map f.toRingHom (Matrix.SpecialLinearGroup.map (algebraMap F A) M) =
      Matrix.SpecialLinearGroup.map (algebraMap F B) M :=
  Subtype.ext (by ext i j; exact f.commutes _)

omit [NumberField F] in
theorem glMap_algebraMap_comp {A B : Type} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    (f : A →ₐ[F] B) (h : Matrix.GeneralLinearGroup (Fin 2) F) :
    glMap f.toRingHom (glMap (algebraMap F A) h) = glMap (algebraMap F B) h :=
  Units.ext (by ext i j; exact f.commutes _)

theorem coordinates_extend (y : AdelicGroupPoints F (group F)) :
    coordinates F (AlgebraicClosure F ⊗[F] Adeles F)
        (TensorGaloisPoint.extend F (AlgebraicClosure F) (Adeles F) (group F) y) =
      Matrix.SpecialLinearGroup.map
        (Algebra.TensorProduct.includeRight :
          Adeles F →ₐ[F] AlgebraicClosure F ⊗[F] Adeles F).toRingHom
        (coordinates F (Adeles F) y) :=
  coordinates_map _ y

theorem coordinates_geometricDiagonal (q : Lie.AffinePoints (group F) (AlgebraicClosure F)) :
    coordinates F (AlgebraicClosure F ⊗[F] Adeles F) (geometricDiagonal F (group F) q) =
      Matrix.SpecialLinearGroup.map
        (Algebra.TensorProduct.includeLeft :
          AlgebraicClosure F →ₐ[F] AlgebraicClosure F ⊗[F] Adeles F).toRingHom
        (coordinates F (AlgebraicClosure F) q) :=
  coordinates_map _ q

variable {d : F}

/-- The identification of the adelic torus with a centralizer carried by the reference
representative agrees, after the rational torus isomorphism, with the identification
transported from the trace-indexed torus. -/
theorem adelic_compare (w₀ : Torus d) (hw₀ : w₀.val.val.im ≠ 0) (z : StrongClass F (group F))
    [IsAffine z.rep.a.torus.toGrp.X.left] [LocallyOfFiniteType z.rep.a.torus.toGrp.X.hom]
    (h : Matrix.GeneralLinearGroup (Fin 2) F)
    (hh : rationalSection d w₀ ≫ (conjHom F h).hom.hom = z.rep.element)
    (x : AdelicGroupPoints F (group F)) (g' : OverAdeles F (group F))
    (φ : AdelicGroupPoints F z.rep.a.torus.toGrp ≃ₜ* twistedCentralizer (MonoidHom.id _) x)
    (hC1 : g' * TensorGaloisPoint.extend F (AlgebraicClosure F) (Adeles F) (group F) x * g'⁻¹ =
      geometricDiagonal F (group F) ((InnerIdentification.refl (group F)).point z))
    (hC2 : ∀ t, g' * TensorGaloisPoint.extend F (AlgebraicClosure F) (Adeles F) (group F)
      (φ t).val * g'⁻¹ = (InnerIdentification.refl (group F)).torusMap z t)
    (g : Matrix.GeneralLinearGroup (Fin 2) (Adeles F))
    (hg : Transports (Matrix.SpecialLinearGroup.map (Global.diagonal F) (embed d w₀))
      (coordinates F (Adeles F) x) g)
    (e' : AdelicGroupPoints F (schemeTorus d).toGrp ≃ₜ* twistedCentralizer (MonoidHom.id _) x)
    (he' : ∀ w, Transports (embed (algebraMap F (Adeles F) d)
        (affineTorusEquiv d (CommAlgCat.of F (Adeles F)) w))
      (coordinates F (Adeles F) (e' w).val) g)
    (w : AdelicGroupPoints F (schemeTorus d).toGrp) :
    φ (AdelicGroupPoints.adelicPointsIso F (torusIso w₀ hw₀ z.rep h hh) w) = e' w := by
  let iA : Adeles F →ₐ[F] AlgebraicClosure F ⊗[F] Adeles F := Algebra.TensorProduct.includeRight
  let iK : AlgebraicClosure F →ₐ[F] AlgebraicClosure F ⊗[F] Adeles F :=
    Algebra.TensorProduct.includeLeft
  let s := AdelicGroupPoints.adelicPointsIso F (torusIso w₀ hw₀ z.rep h hh) w
  let Ew := embed (algebraMap F (Adeles F) d) (affineTorusEquiv d (CommAlgCat.of F (Adeles F)) w)
  let G'' := Matrix.SpecialLinearGroup.toGL
    (coordinates F (AlgebraicClosure F ⊗[F] Adeles F) g')
  have E1 : G'' * Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map iA.toRingHom
      (coordinates F (Adeles F) x)) * G''⁻¹ =
      Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map
        (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F)) (rationalCoordinates z.rep.element)) := by
    have h1 := congrArg (fun q => Matrix.SpecialLinearGroup.toGL
      (coordinates F (AlgebraicClosure F ⊗[F] Adeles F) q)) hC1
    simp only [map_mul, map_inv] at h1
    have hx := congrArg Matrix.SpecialLinearGroup.toGL (coordinates_extend x)
    have hq := congrArg Matrix.SpecialLinearGroup.toGL
      (coordinates_geometricDiagonal ((InnerIdentification.refl (group F)).point z))
    have hr : Matrix.SpecialLinearGroup.map iK.toRingHom (coordinates F (AlgebraicClosure F)
        ((InnerIdentification.refl (group F)).point z)) =
        Matrix.SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F))
          (rationalCoordinates z.rep.element) := by
      change Matrix.SpecialLinearGroup.map iK.toRingHom (coordinates F (AlgebraicClosure F)
        (extendSection F (group F) (AlgebraicClosure F) z.rep.element)) = _
      rw [coordinates_extendSection, map_algebraMap_comp]
    calc _ = _ := congrArg (fun M => G'' * M * G''⁻¹) hx.symm
      _ = _ := h1
      _ = _ := hq.trans (congrArg Matrix.SpecialLinearGroup.toGL hr)
  have E0 : glMap iA.toRingHom g * Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map
      (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F)) (embed d w₀)) * (glMap iA.toRingHom g)⁻¹ =
      Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map iA.toRingHom
        (coordinates F (Adeles F) x)) := by
    have h0 := congrArg (glMap iA.toRingHom) hg
    simp only [map_mul, map_inv, glMap_toGL] at h0
    rw [map_algebraMap_comp] at h0
    exact h0
  have Eh : glMap (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F)) h *
      Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map
        (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F)) (embed d w₀)) *
      (glMap (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F)) h)⁻¹ =
      Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map
        (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F)) (rationalCoordinates z.rep.element)) := by
    have hΓ : rationalCoordinates z.rep.element = conjSL h (embed d w₀) := by
      rw [← hh, rationalCoordinates_conjHom, rationalCoordinates_rationalSection]
    have h2 := congrArg (glMap (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F)))
      (toGL_conjSL h (embed d w₀))
    simp only [map_mul, map_inv, glMap_toGL] at h2
    rw [hΓ]
    exact h2.symm
  have EC : ∀ u : Matrix.GeneralLinearGroup (Fin 2) (AlgebraicClosure F ⊗[F] Adeles F),
      u * Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map
        (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F)) (embed d w₀)) =
        Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map
          (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F)) (embed d w₀)) * u →
      u * Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map iA.toRingHom Ew) =
        Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map iA.toRingHom Ew) * u := by
    intro u hu
    refine commute_of_shape (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F) d) u _ _
      (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F) w₀.val.val.re)
      (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F) w₀.val.val.im)
      (iA (affineTorusEquiv d (CommAlgCat.of F (Adeles F)) w).val.val.re)
      (iA (affineTorusEquiv d (CommAlgCat.of F (Adeles F)) w).val.val.im) ?_ ?_
      ((IsUnit.mk0 _ hw₀).map (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F))) hu
    · change (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F)).mapMatrix (matrix d w₀.val.val) = _
      rw [matrix_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · change iA.toRingHom.mapMatrix
        (matrix _ (affineTorusEquiv d (CommAlgCat.of F (Adeles F)) w).val.val) = _
      rw [matrix_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [AlgHom.commutes]
  have E2 : G'' * Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map iA.toRingHom
      (coordinates F (Adeles F) (φ s).val)) * G''⁻¹ =
      Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map iA.toRingHom
        (coordinates F (Adeles F) (s ≫ z.rep.a.inclusion.hom.hom))) := by
    have h3 := congrArg (fun q => Matrix.SpecialLinearGroup.toGL
      (coordinates F (AlgebraicClosure F ⊗[F] Adeles F) q)) (hC2 s)
    simp only [map_mul, map_inv] at h3
    have hx := congrArg Matrix.SpecialLinearGroup.toGL (coordinates_extend (φ s).val)
    have hy := congrArg Matrix.SpecialLinearGroup.toGL
      (coordinates_extend (s ≫ z.rep.a.inclusion.hom.hom))
    calc _ = _ := congrArg (fun M => G'' * M * G''⁻¹) hx.symm
      _ = _ := h3
      _ = _ := Eq.trans (congrArg (fun q => Matrix.SpecialLinearGroup.toGL
          (coordinates F (AlgebraicClosure F ⊗[F] Adeles F) q))
          (Category.assoc ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
            (Algebra.TensorProduct.includeRight :
              Adeles F →ₐ[F] AlgebraicClosure F ⊗[F] Adeles F)).op) s
            z.rep.a.inclusion.hom.hom :)) hy
  have E5 : Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map iA.toRingHom
      (coordinates F (Adeles F) (s ≫ z.rep.a.inclusion.hom.hom))) =
      glMap (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F)) h *
        Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map iA.toRingHom Ew) *
        (glMap (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F)) h)⁻¹ := by
    have hs : s ≫ z.rep.a.inclusion.hom.hom =
        (w ≫ (schemeEmbed d).hom.hom) ≫ (conjHom F h).hom.hom := by
      change (w ≫ (torusHom w₀ hw₀ z.rep h hh).hom.hom) ≫ _ = _
      rw [Category.assoc, ← Grp.comp_hom_hom, torusHom_comp, Grp.comp_hom_hom, Category.assoc]
    rw [hs, coordinates_conjHom, affinePointsEquiv_schemeEmbed, map_conjSL,
      glMap_algebraMap_comp, toGL_conjSL]
  have ET : glMap iA.toRingHom g * Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map iA.toRingHom Ew) * (glMap iA.toRingHom g)⁻¹ =
      Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map iA.toRingHom
        (coordinates F (Adeles F) (e' w).val)) := by
    have h4 := congrArg (glMap iA.toRingHom) (he' w)
    simp only [map_mul, map_inv, glMap_toGL] at h4
    exact h4
  apply Subtype.ext
  apply TensorGaloisPoint.extend_injective F (AlgebraicClosure F) (Adeles F) (group F)
  apply (coordinates F (AlgebraicClosure F ⊗[F] Adeles F)).injective
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [coordinates_extend, coordinates_extend]
  calc Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map iA.toRingHom
        (coordinates F (Adeles F) (φ s).val))
      = G''⁻¹ * (G'' * Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map iA.toRingHom
        (coordinates F (Adeles F) (φ s).val)) * G''⁻¹) * G'' := by group
    _ = G''⁻¹ * (glMap (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F)) h *
        Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map iA.toRingHom Ew) *
        (glMap (algebraMap F (AlgebraicClosure F ⊗[F] Adeles F)) h)⁻¹) * G'' := by rw [E2, E5]
    _ = glMap iA.toRingHom g * Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.map iA.toRingHom Ew) * (glMap iA.toRingHom g)⁻¹ :=
      conj_crux _ _ _ _ _ _ _ E1 E0 Eh EC
    _ = _ := ET

end Comparison

section Pointwise

/-- At a point of the locus of a strong class whose representative is geometrically conjugate
to a regular point `w₀` of a norm-one torus, the centralizer measure transported from the
torus of `w₀` is a multiple of the centralizer measure carried from the reference torus, and the
two torus covolumes differ by the same factor. -/
theorem pointwise (I : TraceIndex p) (m : RegularOrbitalData (InnerIdentification.refl (group F)))
    (V : TorusVolumes p) (M : OrbitalData I m.dg) (hM : M.Transported V)
    (E : Quadratics F) (w₀ : RegularPoints (p E).d)
    (z : StrongClass F (group F)) (hz : z.rep.stable = geometric w₀.val)
    (x : adelicLocus F (group F) ((InnerIdentification.refl (group F)).image z))
    (hx : x.val ∈ adelicLocus F (group F) (I.cl (I.tr ⟨E, w₀⟩))) :
    ∃ c : NNReal, (M.measures (I.tr ⟨E, w₀⟩)).centralizer ⟨x.val, hx⟩ =
        c • (m.measures z).centralizer x ∧
      (V E).covolume = c * (m.dt z).covolume := by
  let := (m.dt z).affine
  let := (m.dt z).finiteType
  have : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
  obtain ⟨h, hh⟩ := exists_conjHom w₀.val w₀.property z.rep.element hz
  obtain ⟨g', φ, hC1, hC2, hdc⟩ := m.carried z x
  obtain ⟨⟨g, hg⟩, hT⟩ := hM E w₀ ⟨x.val, hx⟩
  obtain ⟨e', he', hcent⟩ := hT g hg
  let σ := torusIso w₀.val w₀.property z.rep h hh
  have hcomp : ∀ w, φ (AdelicGroupPoints.adelicPointsIso F σ w) = e' w :=
    adelic_compare w₀.val w₀.property z h hh x.val g' φ hC1 hC2 g hg e' he'
  have : (m.dt z).full.IsHaarMeasure := (m.dt z).haar
  have : ((V E).transport σ).full.IsHaarMeasure := ((V E).transport σ).haar
  obtain ⟨c, -, hc⟩ := exists_haar_eq_smul ((V E).transport σ).full (m.dt z).full
  refine ⟨c, ?_, ?_⟩
  · rw [hcent, hdc]
    have he : (e' : AdelicGroupPoints F (schemeTorus (p E).d).toGrp → _) =
        φ ∘ AdelicVolume.adelicIso σ := funext fun w => (hcomp w).symm
    rw [he, ← Measure.map_map (map_continuous φ).measurable
      (map_continuous (AdelicVolume.adelicIso σ)).measurable, ← AdelicVolume.transport_full, hc,
      Measure.map_smul]
    exact (map_continuous φ).measurable.aemeasurable
  · rw [← AdelicVolume.transport_covolume (V E) σ,
      AdelicVolumeProof.covolume_eq_smul (m.dt z) ((V E).transport σ) (c : ENNReal)
        (by rw [hc]; exact ENNReal.smul_def c _)]
    simp

/-- The locus of a strong class equals the locus of the trace of a regular torus point in
its geometric class. -/
theorem locus_eq (I : TraceIndex p) (E : Quadratics F) (w₀ : RegularPoints (p E).d)
    (z : StrongClass F (group F)) (hz : z.rep.stable = geometric w₀.val) :
    adelicLocus F (group F) ((InnerIdentification.refl (group F)).image z) =
      adelicLocus F (group F) (I.cl (I.tr ⟨E, w₀⟩)) :=
  congrArg (adelicLocus F (group F))
    ((refl_image z).trans (z.property.choose_spec.symm.trans (hz.trans (I.cl_spec E w₀).symm)))

/-- The covolume times the orbital integral at a point of the locus is the same in the
carried normalization and in the transported one. -/
theorem pointwise_orbital (I : TraceIndex p)
    (m : RegularOrbitalData (InnerIdentification.refl (group F)))
    (V : TorusVolumes p) (M : OrbitalData I m.dg) (hM : M.Transported V)
    (E : Quadratics F) (w₀ : RegularPoints (p E).d)
    (z : StrongClass F (group F)) (hz : z.rep.stable = geometric w₀.val)
    (x : adelicLocus F (group F) ((InnerIdentification.refl (group F)).image z))
    (hx : x.val ∈ adelicLocus F (group F) (I.cl (I.tr ⟨E, w₀⟩)))
    (f : AdelicGroupPoints F (group F) → ℂ) :
    ((m.dt z).covolume : ℂ) * orbitalValue (m.measures z) f x =
      ((V E).covolume : ℂ) * orbitalValue (M.measures (I.tr ⟨E, w₀⟩)) f ⟨x.val, hx⟩ := by
  let := m.affine
  let := m.finiteType
  obtain ⟨c, hc, hcov⟩ := pointwise I m V M hM E w₀ z hz x hx
  rw [orbitalValue_smul_of_eq (locus_eq I E w₀ z hz) _ _ f x hx c hc, hcov]
  push_cast
  ring

end Pointwise

end NormalizationProof

end Langlands.Stabilization.Elliptic.SL2
