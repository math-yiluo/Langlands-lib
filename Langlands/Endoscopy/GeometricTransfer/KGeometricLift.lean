import Langlands.Endoscopy.GeometricTransfer.KCoverArrow
import Langlands.Endoscopy.GeometricTransfer.KEnclosingWeil
import Langlands.GroupScheme.Torus.Geometry

/-! # A geometric cycle from the torus of the simply connected cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer LocalDuality TwistedConjugacy RealPhase
local notation "L" => AlgebraicClosure ℝ
local notation "Γ" => (L ≃ₐ[ℝ] L)
local notation "B" => CommAlgCat.of ℝ (AlgebraicClosure ℝ)
local notation "S" => Spec (CommRingCat.of ℝ)

namespace RealPhase
open GaloisPointComparison
variable {Z T U : CommGroupScheme S} [LocallyOfFiniteType Z.X.hom] [IsAffineHom Z.X.hom]
  (hZ : IsMultiplicativeType Z.toGrp) (i : Z ⟶ T) (hT : IsTorus T.toGrp)
  (hi : IsClosedSubgroup (CommGroupScheme.groupHom i)) (f : U ⟶ T)

/-- Restriction of geometric characters along the map to the presenting torus. -/
def torusLiftMap : (torusPresentation Z hZ i hT hi).LiftMap (moduleOf U) where
  source := geometricCharacters U
  a := restrict ℝ L (CommGroupScheme.groupHom f)
  equivariant x := congrArg ofAdd (rationalCharacters.characterRestrict_galoisRepresentation
    ℝ L (CommGroupScheme.groupHom f) conjugation⁻¹ x.toAdd)

/-- Complex character coordinates on the geometric points of a real torus. -/
def torusCoordinates (h : IsTorus T.toGrp) : affinePoints T.toGrp B ≃* (moduleOf T →* ℂˣ) := by
  letI : Smooth T.X.hom := h.smooth
  letI : IsAffineHom T.X.hom := h.isConnectedReductive_of_fieldSplitting.isAffineHom
  exact (realCoordinates T h.isMultiplicativeType).eval

theorem torusCoordinates_apply (a : affinePoints T.toGrp B) (x : moduleOf T) :
    torusCoordinates hT a x = Units.map closure.symm.toMonoidHom (evaluation ℝ L T.toGrp a x) := by
  let : Smooth T.X.hom := hT.smooth
  let : IsAffineHom T.X.hom := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  exact realCoordinates_eval T hT.isMultiplicativeType a x

private theorem coordinates_gal {A M : Type} [CommGroup A] [MulDistribMulAction Γ A]
    [CommGroup M] (D : Coordinates conjugation A M) (C : Characters M)
    (h : ∀ x, D.τ x = C.τ x) (g : Γ) (a : A) :
    D.eval (g • a) = C.points g (D.eval a) := by
  rcases galois_cases g with rfl | rfl
  · rw [one_smul, map_one]; rfl
  apply MonoidHom.ext
  intro x
  rw [Characters.points_apply, D.gal, h]

theorem torusCoordinates_gal (g : Γ) (a : affinePoints T.toGrp B) :
    torusCoordinates hT (g • a) = (geometricCharacters T).points g (torusCoordinates hT a) := by
  let : Smooth T.X.hom := hT.smooth
  let : IsAffineHom T.X.hom := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  exact coordinates_gal (realCoordinates T hT.isMultiplicativeType) (geometricCharacters T)
    (realCoordinates_τ T hT.isMultiplicativeType) g a

theorem torusCoordinates_map (hU : IsTorus U.toGrp) (a : affinePoints U.toGrp B) :
    (torusCoordinates hU a).comp (restrict ℝ L (CommGroupScheme.groupHom f)) =
    torusCoordinates hT (affinePointsTarget U.toGrp (CommGroupScheme.groupHom f) B a) := by
  apply MonoidHom.ext
  intro x
  rw [MonoidHom.comp_apply, torusCoordinates_apply, torusCoordinates_apply]
  exact congrArg (Units.map closure.symm.toMonoidHom)
    (evaluation_restrict ℝ L (CommGroupScheme.groupHom f) a x.toAdd)

theorem torusCoordinates_inclusion (a : affinePoints Z.toGrp B) :
    torusCoordinates hT (affinePointsTarget Z.toGrp (CommGroupScheme.groupHom i) B a) =
    (torusPresentation Z hZ i hT hi).inclusion.incl a := by
  apply MonoidHom.ext
  intro x
  rw [torusCoordinates_apply]
  exact (torusPresentation_inclusion Z hZ i hT hi a x.toAdd).symm

theorem exists_torusLift (hU : IsTorus U.toGrp) (c : Cocycle Γ (affinePoints Z.toGrp B))
    (hc : IsLocallyConstant c.val)
    (hy : torusH1Map ℝ L i (lcClass c hc) ∈ (torusH1Map ℝ L f).range) :
    Nonempty ((torusLiftMap hZ i hT hi f).Lift c) := by
  obtain ⟨y, he⟩ := hy
  obtain ⟨e, hl, he'⟩ := y.property
  rw [show y = lcClass e hl from Subtype.ext he'.symm] at he
  obtain ⟨v, hv⟩ := Quotient.exact (congrArg Subtype.val he.symm)
  refine ⟨⟨fun g => torusCoordinates hU (e.val g), torusCoordinates hT v,
    hl.comp (torusCoordinates hU), fun g k => ?_, fun g => ?_⟩⟩
  · rw [e.property, map_mul, torusCoordinates_gal]
    rfl
  · change (torusCoordinates hU (e.val g)).comp (restrict ℝ L (CommGroupScheme.groupHom f)) = _
    have h : affinePointsTarget U.toGrp (CommGroupScheme.groupHom f) B (e.val g) =
        v⁻¹ * affinePointsTarget Z.toGrp (CommGroupScheme.groupHom i) B (c.val g) * g • v := hv g
    rw [torusCoordinates_map, h, map_mul, map_mul, map_inv, torusCoordinates_gal,
      torusCoordinates_inclusion hZ i hT hi, mul_comm _ ((torusPresentation Z hZ i hT hi).inclusion.incl _),
      mul_assoc]
    rfl

end RealPhase

namespace KFrame
open AlgebraicFundamentalGroup
variable {K : MW.KSpace} {p : K.points} (m : RegularModel (K.θ p.1) p.2)
  (hθ : FiniteGeometricOuterOrder (K.θ p.1)) (E : m.EnclosingTorus)
local notation "C" => (torusChoice m E)
private local instance : LocallyOfFiniteType m.full.X.hom := inferInstanceAs (LocallyOfFiniteType m.Z.X.hom)
private local instance : IsAffineHom m.full.X.hom := m.affine

/-- The character map of the inverse image of the enclosing torus in the cover. -/
def coverLiftMap : (enclosingPresentation m hθ E).LiftMap (moduleOf (C).scTorus) :=
  torusLiftMap (full_multiplicative m hθ) E.j E.maximal.1 (enclosing_closed m E) (C).scToTorus

theorem exists_coverLift (z : CentralCocycle K p) :
    Nonempty ((coverLiftMap m hθ E).Lift (z.liftCocycle m.toSemisimpleModel)) := by
  have h := (mem_classGroupIn m E (z.toH1 m.toSemisimpleModel)).mpr
    (z.mem_fiber m.toSemisimpleModel)
  have hl : IsLocallyConstant (z.liftCocycle m.toSemisimpleModel).val := by
    let f : L →ₐ[ℝ] ℂ := IsAlgClosed.lift
    let : FiniteDimensional ℝ L := FiniteDimensional.of_injective f.toLinearMap f.injective
    exact IsLocallyConstant.of_discrete _
  exact exists_torusLift (full_multiplicative m hθ) E.j E.maximal.1 (enclosing_closed m E)
    (C).scToTorus (C).scPreimage_isTorus _ hl h

end KFrame
end Langlands.Endoscopy.GeometricTransfer
