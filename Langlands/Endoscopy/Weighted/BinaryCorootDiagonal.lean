import Langlands.Endoscopy.Weighted.GeometricBinaryTransport
import Langlands.Endoscopy.Weighted.LatticeStabilizerIntegral
import Langlands.Endoscopy.Weighted.LeviHeightProof
import Langlands.GroupScheme.Rational.PieceTorusCharacter
import Langlands.GroupScheme.GmBasePointCharacter

/-! # The diagonal of the geometric binary homomorphism -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite GroupScheme Ngo Nonstandard
open GroupScheme.SplitExistence GroupScheme.LinkedRootParametrization GeometricLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000

namespace GeometricLie
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
local notation "b" => algebraBaseMap F K
local notation "extG" H => Functor.obj (GroupScheme.baseChange b) H
local notation "testK" => Functor.obj (algSpec (CommRingCat.of F)) (op (CommAlgCat.of F K))

theorem sectionMap_constant (g : rationalPoints G) :
    sectionMap K G g = G.constantPoint g testK := by
  simp only [sectionMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← Geometry.Building.constantPoint_eq_sectionsCoeffEquiv, GaloisPoint.extend,
    affinePointMap_apply, GroupScheme.constantPoint_naturality]

theorem overField_map (f : G ⟶ M) (x : rationalPoints (extG G)) :
    overField K M (rationalPoints.map ((GroupScheme.baseChange b).map f) x) =
      overField K G x ≫ f.hom.hom := by
  simp only [overField, MulEquiv.trans_apply, AffineWeil.sectionsCoeffEquiv_target]
  exact Lie.affineBaseChangeEquiv_target F K f (A := K) (AffineWeil.sectionsCoeffEquiv K _ x)

theorem overField_character {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : T.toGrp ⟶ M) (s : rationalPoints (extG T.toGrp)) (χ : rationalCharacters M)
    (t : Fˣ) (h : rationalCharacterEval
      ((rationalCharacters.equivCharacterLattice ((CommGroupScheme.baseChange b).obj T)).symm
        (characterLattice.baseChange b T (characterRestrict f χ))) s =
      Units.map (algebraMap F K).toMonoidHom t) :
    (overField K T.toGrp s ≫ f.hom.hom) ≫ χ.toMul.hom.hom =
      sectionMap K (Gm (Spec (CommRingCat.of F))).toGrp (gmBasePoint t) := by
  apply (Gm.algebraPointsEquiv (R := CommRingCat.of F) K).injective
  rw [sectionMap_constant]
  refine Eq.trans ?_ (affinePointsEquiv_constantPoint_gmBasePoint t K).symm
  rw [Category.assoc]
  change Lie.characterValue (T := T) (characterRestrict f χ)
    (Lie.affineBaseChangeEquiv F K T.toGrp K (AffineWeil.sectionsCoeffEquiv K _ s)) = _
  rw [← Lie.characterValue_baseChange]
  apply Units.ext
  exact (RationalLie.characterValue_sectionsCoeffEquiv
    (characterLattice.baseChange b T (characterRestrict f χ)) s).trans (congrArg Units.val h)

end GeometricLie

namespace LocalLevi
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D : BasedDatum} {S : Set D.I} {Γ : Type v} [Group Γ] [Finite Γ]
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} (C : LocalLevi π ρ S)
local notation "K" => SeparableClosure F
local notation "base" => algebraBaseMap F K
local notation "pin" => C.Q.toSplitPinning

/-- The ambient pinned torus viewed inside the common Levi. -/
def ambientTorusToLevi : C.Q.torus.toGrp ⟶ C.M :=
  CommGroupScheme.groupHom C.torus.inv ≫ C.P.inclusion

theorem ambientTorusToLevi_comp : C.ambientTorusToLevi ≫ C.i = C.Q.inclusion := by
  rw [ambientTorusToLevi, Category.assoc, C.commutes]
  exact (CommGroupScheme.groupIso C.torus).inv_hom_id_assoc _

theorem ambientTorusToLevi_weight (χ : rationalCharacters C.M) :
    characterLattice.baseChange base C.Q.torus (characterRestrict C.ambientTorusToLevi χ) =
      C.A.weight (LeviHeight.restrict C.P C.L χ) := by
  change characterLattice.baseChange base C.Q.torus
    (C.torus.inv ≫ (characterRestrict C.P.inclusion χ : characterLattice C.P.torus)) = _
  rw [characterLattice.baseChange_precomp, ← LeviHeightProof.weight_restrict C.P C.L,
    ← C.lattice, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

attribute [local instance] Facet.affineBaseChange

/-- The geometric coroot evaluated in the Levi. -/
def corootInLevi (j : C.Q.rootIndex) (t : Kˣ) : Points K C.M :=
  overField K C.Q.torus.toGrp ((pin).torusCocharacterPoint ((pin).rootDatum.coroot j) t) ≫
    C.ambientTorusToLevi.hom.hom

theorem corootInLevi_comp (j : C.Q.rootIndex) (t : Kˣ) :
    C.corootInLevi j t ≫ C.i.hom.hom =
      overField K C.G (cocharacterPoint (pin).inclusion ((pin).rootDatum.coroot j) t) := by
  rw [corootInLevi, Category.assoc, ← Grp.comp_hom_hom, C.ambientTorusToLevi_comp,
    SplitPinning.cocharacterPoint_eq_map]
  exact (overField_map C.Q.inclusion _).symm

theorem corootInLevi_eval (j : C.Q.rootIndex) (t : Fˣ) (χ : rationalCharacters C.M) :
    C.corootInLevi j (Units.map (algebraMap F K).toMonoidHom t) ≫ χ.toMul.hom.hom =
      sectionMap K (Gm (Spec (CommRingCat.of F))).toGrp (gmBasePoint
        (t ^ D.datum.toLinearMap (LeviHeight.restrict C.P C.L χ)
          (D.datum.coroot (C.A.index j).val))) := by
  apply overField_character
  rw [C.ambientTorusToLevi_weight, map_zpow]
  have h := C.A.pairing j (LeviHeight.restrict C.P C.L χ)
  rw [(pin).isRootDatum.1] at h
  rw [← h]
  exact (pin).charEval_torusCocharacterPoint _ _ _

variable {C} {j : C.Q.rootIndex}
    (N : KostantRootMaps.RootLift C.Q.toSplitPinning
      ((latticeFixer C.B).comap (overField (SeparableClosure F) C.G).toMonoidHom) j)
    (r : KostantRootMaps C.Q.toSplitPinning (fun _ => 1)) (m : Points (SeparableClosure F) C.M)

theorem binary_diagonal : C.CorootDiagonal (C.A.index j).val
    ((MulAut.conj (m ≫ C.i.hom.hom)).toMonoidHom.comp
      ((overField K C.G).toMonoidHom.comp (N.binary r))) := by
  intro t
  refine ⟨m * C.corootInLevi j (Units.map (algebraMap F K).toMonoidHom t) * m⁻¹, ?_, fun χ => ?_⟩
  · rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, C.corootInLevi_comp,
      MonoidHom.comp_apply, MonoidHom.comp_apply, N.binary_diag]
    rfl
  · rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, C.corootInLevi_eval,
      mul_comm, inv_mul_cancel_left]
    rfl

end LocalLevi
end Langlands.Endoscopy.Weighted
