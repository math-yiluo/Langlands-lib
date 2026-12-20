import Langlands.Endoscopy.Weighted.CorootCorrection
import Langlands.Endoscopy.Weighted.TwistedSplitComponent
import Langlands.GroupScheme.Rational.CorootRationalGaloisTransport
import Langlands.GroupScheme.Rational.GaloisPinningCorootAction

/-! # Integral coroot coordinates in a rational pinning torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison LocalGalois.Separable

universe u v

attribute [local instance] twistedLeviTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m}

local notation "L" => inertiaFixedField F

/-- The correction of a twisted hyperspecial model in integral simple-coroot
coordinates, with the pinning torus defined over the base field. -/
structure RationalCorootChoice (T : TwistedLeviModel B U m) where
  datum : GaloisPinningData F L G
  comparison : datum.toSplitPinning.Iso T.pinning.pin
  identity : comparison.groupIso = Iso.refl _
  factors : List (datum.base.support × (fixedFieldIntegers F)ˣ)
  value : rationalPoints.map T.pinning.pin.inclusion T.pinning.t =
    (factors.map fun a => datum.toSplitPinning.corootRationalPoint a.1.val
      (Units.map (algebraMap (fixedFieldIntegers F) L).toMonoidHom a.2)).prod

namespace RationalCorootChoice

variable (C : RationalCorootChoice T)

private theorem transport (i : C.datum.toSplitPinning.rootIndex) (x : Lˣ) :
    C.datum.toSplitPinning.corootRationalPoint i x ∈
      (corootPoints T.pinning.pin).map (rationalPoints.map T.pinning.pin.inclusion) := by
  let y := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of L)))).symm x
  let a := C.comparison
  have hs := a.square
  rw [show a.groupIso = Iso.refl _ from C.identity, Iso.refl_hom, Category.comp_id] at hs
  let ν := T.pinning.pin.rootDatum.coroot (a.indexEquiv i)
  refine ⟨rationalPoints.map (CommGroupScheme.groupHom ν) y,
    Subgroup.subset_closure ⟨a.indexEquiv i, y, rfl⟩, ?_⟩
  change (y ≫ (CommGroupScheme.groupHom (T.pinning.pin.rootDatum.coroot
    (a.indexEquiv i))).hom.hom) ≫ T.pinning.pin.inclusion.hom.hom =
    y ≫ (C.datum.toSplitPinning.corootHom i).hom.hom
  rw [← a.coroot_eq i, cocharacterLattice.congr_apply, comp_groupHom_comp,
    SplitPinning.corootHom_hom_hom, hs, Grp.comp_hom_hom]
  simp only [Category.assoc]

private theorem conjugate (σ : L ≃ₐ[F] L) (i : C.datum.rootIndex) (x : Lˣ) :
    rationalConjugate F L G σ (C.datum.toSplitPinning.corootRationalPoint i x) ∈
      (corootPoints T.pinning.pin).map (rationalPoints.map T.pinning.pin.inclusion) := by
  let : Smooth G.X.hom := T.isConnectedReductive_ambient.smooth
  let j := (C.datum.galoisAction σ).indexEquiv i
  have he : cocharacterLattice.congr (Iso.refl C.datum.toSplitPinning.torus)
      (C.datum.toSplitPinning.rootDatum.coroot j) =
      cocharacterLattice.galoisRepresentation F L C.datum.torus σ
        (cocharacterLattice.congr (Iso.refl C.datum.toSplitPinning.torus)
          (C.datum.toSplitPinning.rootDatum.coroot i)) := by
    simp only [cocharacterLattice.congr_apply, Iso.refl_hom, Category.comp_id]
    exact C.datum.galoisAction_coroot σ i
  have ht : C.datum.toSplitPinning.inclusion =
      CommGroupScheme.groupHom (Iso.refl C.datum.toSplitPinning.torus).hom ≫
      (GroupScheme.baseChange (algebraBaseMap F L)).map C.datum.inclusion :=
    (Category.id_comp _).symm
  rw [SplitPinning.corootRationalPoint_rationalConjugate F L C.datum.torus C.datum.inclusion
    C.datum.toSplitPinning (Iso.refl _) ht σ i j he x]
  exact C.transport j _

include C in
/-- Ordinary Galois transport of coroots gives the entire orbit condition. -/
theorem isCorootCorrection : IsCorootCorrection T := by
  intro σ
  rw [C.value]
  generalize C.factors = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    exact Subgroup.mul_mem _ (C.conjugate σ a.1.val _) ih

end RationalCorootChoice

end Langlands.Endoscopy.Weighted
