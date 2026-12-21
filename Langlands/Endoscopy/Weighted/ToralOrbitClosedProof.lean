import Langlands.Endoscopy.Weighted.ToralOrbitClosed
import Langlands.Endoscopy.Weighted.ToralOrbitRational
import Langlands.AlgebraicGeometry.PointTopology.AffineBoundedTransport

/-! # Closedness of regular toral rational adjoint orbits -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial CategoryTheory.CartesianMonoidalCategory
open scoped ValuativeRel CategoryTheory.MonObj Matrix

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme MulAction Langlands.AlgebraicGeometry.PointTopology
open scoped GroupScheme.Lie.FieldLie

attribute [local instance] actualDescentLieTop

/-- On the identity test, the structure scalars are the base ring through `Γ(Spec R) ≅ R`. -/
theorem ΓSpecIso_hom_scalarMap (R : CommRingCat.{u}) (r : R) :
    (Scheme.ΓSpecIso R).hom (scalarMap (Over.mk (𝟙 (Spec R))) r) = r := by
  change (Scheme.ΓSpecIso R).hom ((Scheme.ΓSpecIso R).inv r) = r
  exact Iso.inv_hom_id_apply _ _

/-- The rational point of affine space with prescribed coordinates depends continuously on the
coordinates. -/
theorem continuous_constantCoefficientPoint {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : Type) :
    @Continuous (n → F) (RationalPoint F (MatrixRepresentation.coefficientSpace n
      (CommRingCat.of F))) _ (rationalPointTopology F _)
      (fun v => MatrixRepresentation.constantCoefficientPoint v) := by
  let X := MatrixRepresentation.coefficientSpace n (CommRingCat.of F)
  let _ : TopologicalSpace (RationalPoint F X) := rationalPointTopology F X
  rw [(isEmbedding_rationalPointEvaluation F X).isInducing.continuous_iff, continuous_pi_iff]
  intro a
  change Continuous fun v => rationalPointAlgebraHom F X
    (MatrixRepresentation.constantCoefficientPoint v) a
  simp only [rationalPointAlgebraHom_apply_appTop]
  revert a
  change ∀ a : Γ(AffineSpace (ULift.{u} n) (Spec (CommRingCat.of F)), ⊤), Continuous fun v =>
    (Scheme.ΓSpecIso (CommRingCat.of F)).hom
      ((MatrixRepresentation.constantCoefficientPoint v).left.appTop a)
  intro a
  let e := AffineSpace.SpecIso (ULift.{u} n) (CommRingCat.of F)
  have ha : a = e.hom.appTop (e.inv.appTop a) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.hom_inv_id, Scheme.Hom.id_appTop]
    rfl
  obtain ⟨p, hpa⟩ : ∃ p : MvPolynomial (ULift.{u} n) (CommRingCat.of F),
      (Scheme.ΓSpecIso _).inv p = e.inv.appTop a :=
    ⟨(Scheme.ΓSpecIso _).hom (e.inv.appTop a), Iso.hom_inv_id_apply _ _⟩
  rw [ha, ← hpa, AffineSpace.SpecIso_hom_appTop, CommRingCat.comp_apply, Iso.inv_hom_id_apply,
    CommRingCat.ofHom_apply]
  clear hpa ha
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [eval₂Hom_C]
    have hr (v : n → F) : (Scheme.ΓSpecIso (CommRingCat.of F)).hom
        ((MatrixRepresentation.constantCoefficientPoint v).left.appTop
          (((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫
            (AffineSpace (ULift.{u} n) (Spec (CommRingCat.of F)) ↘
              Spec (CommRingCat.of F)).appTop).hom r)) = r := by
      have h := MatrixRepresentation.scalarMap_comp
        (MatrixRepresentation.constantCoefficientPoint (R := CommRingCat.of F) v) r
      change (MatrixRepresentation.constantCoefficientPoint v).left.appTop
        (scalarMap X r) = _ at h
      change (Scheme.ΓSpecIso (CommRingCat.of F)).hom
        ((MatrixRepresentation.constantCoefficientPoint v).left.appTop (scalarMap X r)) = r
      rw [h]
      exact ΓSpecIso_hom_scalarMap _ r
    simp only [hr]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    refine (hp.add hq).congr fun v => ?_
    exact (map_add (((MatrixRepresentation.constantCoefficientPoint v).left.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of F)).hom).hom) _ _).symm
  | mul_X p i hp =>
    simp only [map_mul, eval₂Hom_X']
    have hi (v : n → F) : (Scheme.ΓSpecIso (CommRingCat.of F)).hom
        ((MatrixRepresentation.constantCoefficientPoint v).left.appTop
          (AffineSpace.coord (Spec (CommRingCat.of F)) i)) = v i.down := by
      have h := congrFun (MatrixRepresentation.coefficientCoordinates_coefficientPoint
        (R := CommRingCat.of F) (Over.mk (𝟙 (Spec (CommRingCat.of F))))
        (fun j : n => scalarMap _ (v j))) i.down
      change (MatrixRepresentation.constantCoefficientPoint v).left.appTop
        (AffineSpace.coord (Spec (CommRingCat.of F)) i) = _ at h
      rw [h]
      exact ΓSpecIso_hom_scalarMap _ _
    refine (hp.mul ((continuous_apply i.down).congr fun v => (hi v).symm)).congr fun v => ?_
    exact (map_mul (((MatrixRepresentation.constantCoefficientPoint v).left.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of F)).hom).hom) _ _).symm

/-- The constant point of the coefficient space attached to a Lie vector through the natural
finite Lie coordinates. -/
def liePoint {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (y : Space G) :
    RationalPoint F (MatrixRepresentation.coefficientSpace
      (Fin (Module.finrank F (Additive (lieKernel G F)))) (CommRingCat.of F)) :=
  MatrixRepresentation.constantCoefficientPoint (Lie.coordinateEquiv (Lie.finiteCoordinates G) F y)

theorem liePoint_injective {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] :
    Function.Injective (liePoint G) := by
  intro y w h
  apply (Lie.coordinateEquiv (Lie.finiteCoordinates G) F).injective
  funext i
  have h' := congrFun (congrArg MatrixRepresentation.coefficientCoordinates h) i
  simp only [liePoint, MatrixRepresentation.constantCoefficientPoint,
    MatrixRepresentation.coefficientCoordinates_coefficientPoint] at h'
  have h'' := congrArg (Scheme.ΓSpecIso (CommRingCat.of F)).hom h'
  rwa [ΓSpecIso_hom_scalarMap, ΓSpecIso_hom_scalarMap] at h''

set_option maxRecDepth 4096 in
/-- The coefficient-space action of the coordinate adjoint representation carries the point of a
Lie vector to the point of its adjoint translate. -/
theorem act_liePoint {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (g : rationalPoints G) (y : Space G) :
    (Lie.adjointRepresentation (Lie.finiteCoordinates G)).schemeAction.act g (liePoint G y) =
      liePoint G (g • y) := by
  let c := Lie.finiteCoordinates G
  let e := Lie.coordinateEquiv c F
  let ρ := Lie.adjointRepresentation c
  have key : (ρ.rationalMatrix g : Matrix _ _ F) *ᵥ e y = e (g • y) := by
    rw [MatrixRepresentation.rationalMatrix_eq_affineMatrix]
    exact Lie.adjointRepresentation_affineAction c (CommAlgCat.of (CommRingCat.of F) F)
      (AffineWeil.sectionsCoeffEquiv F G g) y
  apply MatrixRepresentation.coefficientCoordinates_injective
  rw [MatrixRepresentation.coefficientCoordinates_act]
  simp only [liePoint, MatrixRepresentation.constantCoefficientPoint,
    MatrixRepresentation.coefficientCoordinates_coefficientPoint]
  funext i
  apply (Scheme.ΓSpecIso (CommRingCat.of F)).commRingCatIsoToRingEquiv.injective
  change (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom _ =
    (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom _
  rw [RingHom.map_mulVec]
  change ((ρ.rationalMatrix g : Matrix _ _ F) *ᵥ fun j => (Scheme.ΓSpecIso (CommRingCat.of F)).hom
    (scalarMap (Over.mk (𝟙 (Spec (CommRingCat.of F)))) (e y j))) i =
      (Scheme.ΓSpecIso (CommRingCat.of F)).hom
        (scalarMap (Over.mk (𝟙 (Spec (CommRingCat.of F)))) (e (g • y) i))
  have hw : (fun j => (Scheme.ΓSpecIso (CommRingCat.of F)).hom
      (scalarMap (Over.mk (𝟙 (Spec (CommRingCat.of F)))) (e y j))) = e y :=
    funext fun j => by rw [ΓSpecIso_hom_scalarMap]
  rw [ΓSpecIso_hom_scalarMap, hw]
  exact congrFun key i

/-- Let `G` be a connected reductive group over a nonarchimedean local field of characteristic
zero, and let `x` be a Lie vector whose full centralizer is represented by a maximal torus. Then
the rational adjoint orbit of `x` is closed. -/
theorem toralOrbitClosed : ToralOrbitClosedStatement.{u} := by
  intro F _ _ _ _ _ G _ _ _ hG x _ S t ht hrep
  let c := Lie.finiteCoordinates G
  let ρ := Lie.adjointRepresentation c
  let X := MatrixRepresentation.coefficientSpace
    (Fin (Module.finrank F (Additive (lieKernel G F)))) (CommRingCat.of F)
  let _ : TopologicalSpace (RationalPoint F X) := rationalPointTopology F X
  have : LocallyOfFiniteType X.hom :=
    inferInstanceAs (LocallyOfFiniteType (AffineSpace (ULift.{u}
      (Fin (Module.finrank F (Additive (lieKernel G F))))) (Spec (CommRingCat.of F)) ↘ _))
  have hv : ∀ (Z : Over (Spec (CommRingCat.of F))) (s : Z ⟶ S.X),
      ρ.schemeAction.act (s ≫ t.hom.hom) (toUnit Z ≫ liePoint G x) = toUnit Z ≫ liePoint G x := by
    intro Z s
    have hm : s ≫ t.hom.hom ∈ (SubgroupFunctor.range t).carrier Z :=
      SubgroupFunctor.mem_range.2 ⟨s, rfl⟩
    rw [hrep.2, Lie.elementCentralizer_eq_adjointRepresentation_stabilizer c x.toMul] at hm
    exact hm
  have hclosed := TorusFixedOrbit.isClosed_range_act_of_torus hG ρ.schemeAction ht (liePoint G x) hv
  have hcont : Continuous (liePoint G) :=
    (continuous_constantCoefficientPoint _).comp
      (IsModuleTopology.continuous_of_linearMap (Lie.coordinateEquiv c F).toLinearMap)
  have horbit : orbit (rationalPoints G) x =
      liePoint G ⁻¹' Set.range fun g : rationalPoints G => ρ.schemeAction.act g (liePoint G x) := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, act_liePoint G g x⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, liePoint_injective G ((act_liePoint G g x).symm.trans hg)⟩
  rw [horbit]
  exact hclosed.preimage hcont

end Langlands.Endoscopy.Weighted.RationalLie
