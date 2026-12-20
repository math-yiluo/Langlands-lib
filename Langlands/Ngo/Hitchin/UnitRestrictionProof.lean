import Langlands.Ngo.Hitchin.UnitRestriction
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionUniqueness
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionSmooth
import Langlands.AlgebraicGeometry.AlgebraicSpace.LocalRepresentationProperties
import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceWeilRestriction
import Langlands.Algebra.Polynomial.Laurent.Smooth

/-! # Units on a finite locally free cover are represented

For a finite, flat morphism `p : X ⟶ Y` locally of finite presentation, the presheaf
`T ↦ Γ(T ×_Y X, 𝒪)ˣ` on schemes over `Y` is represented by a smooth affine commutative
group scheme over `Y`. Over an affine chart `Spec R ⟶ Y` the cover is `Spec B` for a finite
projective `R`-algebra `B`, and the affine Weil restriction of `𝔾ₘ` along `Spec B ⟶ Spec R`
represents the restricted presheaf. The presheaf is an fppf sheaf, so these local
representing objects glue to a scheme over `Y`, whose structure morphism is affine and smooth
because it is so over every chart.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Ngo.Hitchin
namespace UnitRestriction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ### The multiplicative group over an arbitrary base -/

/-- `𝔾ₘ` is smooth over every base: it is the base change of `Spec ℤ[t, t⁻¹] ⟶ Spec ℤ`. -/
instance gm_smooth (S : Scheme.{u}) : Smooth (Gm.scheme S).hom := by
  have : Smooth Gm.overSpecZ.{u}.hom := by
    change Smooth (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C (R := ULift.{u} ℤ))))
    apply (HasRingHomProperty.Spec_iff (P := @Smooth) (Q := @RingHom.Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  exact MorphismProperty.pullback_snd (P := @Smooth) _ _ this

/-- Over an affine base, `𝔾ₘ` is an affine scheme. -/
instance gm_isAffine (S : Scheme.{u}) [IsAffine S] : IsAffine (Gm.scheme S).left :=
  inferInstanceAs (IsAffine (pullback
    (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C (R := ULift.{u} ℤ)))) (Gm.toSpecZ S)))

/-! ### From a representing object to a commutative group scheme -/

variable {X Y : Scheme.{u}}

/-- The units of the pulled back cover, as a presheaf of commutative groups over `Y`. -/
def unitsPresheaf (p : X ⟶ Y) : (Over Y)ᵒᵖ ⥤ CommGrpCat.{u} :=
  (Over.pullback p).op ⋙ Gm.unitsFunctor X

/-- The commutative group scheme structure carried by a representing object. -/
def groupOfRepresentableBy (p : X ⟶ Y) (V : Over Y)
    (r : (unitsPresheaf p ⋙ forget CommGrpCat).RepresentableBy V) : CommGroupScheme Y :=
  letI := CommGrpObj.ofRepresentableBy V (unitsPresheaf p) r
  { X := V }

/-- A representing object of the units presheaf represents units on the cover as groups. -/
def ofRepresentableBy (p : X ⟶ Y) (V : Over Y)
    (r : (unitsPresheaf p ⋙ forget CommGrpCat).RepresentableBy V) :
    UnitRestriction p (groupOfRepresentableBy p V r) where
  points T := ((yonedaGrpObjIsoOfRepresentableBy V
    (unitsPresheaf p ⋙ forget₂ CommGrpCat GrpCat) r).app (op T)).groupIsoToMulEquiv
  natural a x := r.homEquiv_comp a x

/-- A representing object of the lifted units presheaf represents the units presheaf. -/
def representableByOfIso (p : X ⟶ Y) (V : Over Y)
    (e : (schemeYoneda Y).obj V ≅ unitsPresheaf p ⋙ forget CommGrpCat ⋙ uliftFunctor.{u + 1}) :
    (unitsPresheaf p ⋙ forget CommGrpCat).RepresentableBy V :=
  Functor.representableByUliftFunctorEquiv
    ((Functor.RepresentableBy.equivUliftYonedaIso _ V).symm e)

/-- The lifted units presheaf is an fppf sheaf: it is the Weil restriction of `𝔾ₘ`. -/
theorem isSheaf_units (p : X ⟶ Y) :
    Presheaf.IsSheaf (fppfTopology Y)
      (unitsPresheaf p ⋙ forget CommGrpCat ⋙ uliftFunctor.{u + 1}) := by
  have h := ((weilRestriction p).obj ((schemeSheaf X).obj (Gm.scheme X))).property
  refine (Presheaf.isSheaf_of_iso_iff ?_).mp h
  exact Functor.isoWhiskerLeft (Over.pullback p).op
    (Functor.isoWhiskerRight (Gm.representableBy X).toIso uliftFunctor.{u + 1})

/-! ### Cartesian base change -/

section BaseChange

variable {X' Y' : Scheme.{u}} {b : Y' ⟶ Y} {q : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y}

/-- Along a cartesian square, the units presheaf of the base-changed cover is the
restriction of the units presheaf of the original cover. -/
def unitsSquareIso (h : IsPullback q p' p b) :
    (Over.map b).op ⋙ unitsPresheaf p ≅ unitsPresheaf p' :=
  Functor.isoWhiskerRight (NatIso.op (WeilRestrictionBaseChange.testNatIso h))
    (Gm.unitsFunctor X)

end BaseChange

/-! ### Finite projective algebras -/

section Affine

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [Module.Finite A B] [Module.Projective A B]

/-- The affine Weil restriction of `𝔾ₘ` along `Spec B ⟶ Spec A`. -/
abbrev affineUnits : Over (Spec (CommRingCat.of A)) :=
  affineWeilRestriction A B (Gm.scheme (Spec (CommRingCat.of B)))

/-- The affine Weil restriction of `𝔾ₘ` represents units of the base change to `B`. -/
def affineRepresentableBy :
    (unitsPresheaf (Spec.algebraMap A B) ⋙ forget CommGrpCat).RepresentableBy
      (affineUnits A B) where
  homEquiv {T} := (affineWeilRestrictionTestEquiv A B _ T).trans (Gm.homEquiv _)
  homEquiv_comp {T T'} f x := by
    change Gm.homEquiv _ (affineWeilRestrictionComparison A B _ T (f ≫ x)) = _
    rw [affineWeilRestrictionComparison_natural, Gm.homEquiv_comp]
    rfl

end Affine

/-! ### Affine charts of the base -/

section Chart

variable (p : X ⟶ Y) [IsFinite p]
variable {R : CommRingCat.{u}} (b : Spec R ⟶ Y)

/-- The cover restricted to an affine chart is affine, since `p` is finite. -/
theorem chart_isAffine : IsAffine (pullback p b) := isAffine_of_isAffineHom (pullback.snd p b)

attribute [local instance] chart_isAffine

/-- The structure map from the chart ring to the functions on the pulled back cover. -/
def chartMap : R ⟶ Γ(pullback p b, ⊤) := Gm.specHomEquiv _ R (pullback.snd p b)

/-- The functions on the pulled back cover, as an algebra over the chart ring. -/
abbrev chartAlgebra : Algebra R Γ(pullback p b, ⊤) := (chartMap p b).hom.toAlgebra

attribute [local instance] chartAlgebra

/-- The spectrum of the structure map is the restricted cover, up to `Scheme.isoSpec`. -/
theorem spec_chartMap :
    Spec.map (chartMap p b) = (pullback p b).isoSpec.inv ≫ pullback.snd p b := by
  rw [Iso.eq_inv_comp, Scheme.isoSpec_hom]
  exact (Gm.specHomEquiv _ R).left_inv _

/-- The functions on the restricted cover form a finite algebra over the chart ring. -/
theorem chart_finite : Module.Finite R Γ(pullback p b, ⊤) := by
  have : IsFinite (Spec.map (chartMap p b)) := by rw [spec_chartMap]; infer_instance
  exact (IsFinite.SpecMap_iff _).mp this

attribute [local instance] chart_finite

/-- The functions on the restricted cover form a flat module over the chart ring. -/
theorem chart_flat [Flat p] : Module.Flat R Γ(pullback p b, ⊤) := by
  have : Flat (Spec.map (chartMap p b)) := by rw [spec_chartMap]; infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @Flat) (Q := RingHom.Flat)).mp this

/-- The functions on the restricted cover form a finitely presented algebra. -/
theorem chart_finitePresentation [LocallyOfFinitePresentation p] :
    Algebra.FinitePresentation R Γ(pullback p b, ⊤) := by
  have : LocallyOfFinitePresentation (Spec.map (chartMap p b)) := by
    rw [spec_chartMap]; infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)
    (Q := RingHom.FinitePresentation)).mp this

attribute [local instance] chart_flat chart_finitePresentation

/-- The functions on the restricted cover form a projective module over the chart ring:
finite, finitely presented and flat. -/
theorem chart_projective [Flat p] [LocallyOfFinitePresentation p] :
    Module.Projective R Γ(pullback p b, ⊤) := by
  have : Module.FinitePresentation R Γ(pullback p b, ⊤) :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  exact Module.Flat.projective_of_finitePresentation

attribute [local instance] chart_projective

/-- The chart square: the cover restricted to the chart is the spectrum of its functions. -/
theorem chart_isPullback :
    IsPullback ((pullback p b).isoSpec.inv ≫ pullback.fst p b)
      (Spec.algebraMap R Γ(pullback p b, ⊤)) p b := by
  refine IsPullback.of_iso (IsPullback.of_hasPullback p b) (pullback p b).isoSpec
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · change pullback.snd p b ≫ 𝟙 _ = _ ≫ Spec.map (chartMap p b)
    rw [spec_chartMap, Iso.hom_inv_id_assoc, Category.comp_id]
  · simp
  · simp

/-- The local representing object over an affine chart of the base. -/
abbrev chartUnits [Flat p] [LocallyOfFinitePresentation p] : Over (Spec R) :=
  affineUnits R Γ(pullback p b, ⊤)

/-- Over an affine chart, the restricted units presheaf is represented. -/
def chartRepresentableBy [Flat p] [LocallyOfFinitePresentation p] :
    (((Over.map b).op ⋙ unitsPresheaf p) ⋙ forget CommGrpCat).RepresentableBy
      (chartUnits p b) :=
  (affineRepresentableBy R Γ(pullback p b, ⊤)).ofIso
    (Functor.isoWhiskerRight (unitsSquareIso (chart_isPullback p b)).symm (forget CommGrpCat))

/-- The local identification required for gluing. -/
def chartIso [Flat p] [LocallyOfFinitePresentation p] :
    (schemeYoneda (Spec R)).obj (chartUnits p b) ≅
      (Over.map b).op ⋙ unitsPresheaf p ⋙ forget CommGrpCat ⋙ uliftFunctor.{u + 1} :=
  Functor.RepresentableBy.equivUliftYonedaIso _ _
    (Functor.representableByUliftFunctorEquiv.symm (chartRepresentableBy p b))

end Chart

/-! ### The theorem -/

/-- Units on a finite locally free cover of finite presentation are represented by a smooth
affine commutative group scheme over the base. -/
theorem unitRestrictionStatement_holds : UnitRestrictionStatement.{u} := by
  intro X Y p _ _ _
  obtain ⟨V, ⟨eV⟩⟩ := LocalRepresentation.exists_representation (isSheaf_units p)
    Y.affineCover (fun i => chartUnits p (Y.affineCover.f i))
    (fun i => chartIso p (Y.affineCover.f i))
  refine ⟨groupOfRepresentableBy p V (representableByOfIso p V eV), ?_, ?_,
    ⟨ofRepresentableBy p V (representableByOfIso p V eV)⟩⟩
  · exact LocalRepresentation.property_of_local_representations @IsAffineHom V eV Y.affineCover
      (fun i => chartUnits p (Y.affineCover.f i)) (fun i => chartIso p (Y.affineCover.f i))
      (fun i => inferInstance)
  · exact LocalRepresentation.property_of_local_representations @Smooth V eV Y.affineCover
      (fun i => chartUnits p (Y.affineCover.f i)) (fun i => chartIso p (Y.affineCover.f i))
      (fun i => inferInstance)

end UnitRestriction
end Langlands.Ngo.Hitchin
