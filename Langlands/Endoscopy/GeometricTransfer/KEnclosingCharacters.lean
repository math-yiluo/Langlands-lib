import Langlands.Endoscopy.GeometricTransfer.KCharacterPresentation
import Langlands.Endoscopy.GeometricTransfer.KClassSigns
import Langlands.GroupScheme.SimplyConnected.CenterCharacterQuotient

/-! # A real character presentation from an enclosing torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open GaloisPointComparison

section Field
variable (k K : Type) [Field k] [Field K] [Algebra k K]
  {G H : GroupScheme (Spec (CommRingCat.of k))} (f : H ⟶ G)

/-- Restriction on the full geometric character groups. -/
def restrict : Multiplicative (rationalCharacters (baseChanged k K G)) →*
    Multiplicative (rationalCharacters (baseChanged k K H)) :=
  (characterRestrict ((GroupScheme.baseChange (algebraBaseMap k K)).map f)).toMultiplicative

theorem restrict_apply (x : rationalCharacters (baseChanged k K G)) :
    restrict k K f (ofAdd x) = ofAdd (characterRestrict
      ((GroupScheme.baseChange (algebraBaseMap k K)).map f) x) := rfl

private theorem coeff_map (a : H.affinePoints (CommAlgCat.of k K)) :
    (baseChangeCoeffEquiv k K G).symm (H.affinePointsTarget f (CommAlgCat.of k K) a) =
    rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap k K)).map f)
      ((baseChangeCoeffEquiv k K H).symm a) := by
  apply (baseChangeCoeffEquiv k K G).injective
  rw [MulEquiv.apply_symm_apply, baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply]

theorem evaluation_restrict (a : H.affinePoints (CommAlgCat.of k K))
    (x : rationalCharacters (baseChanged k K G)) :
    evaluation k K H a (restrict k K f (ofAdd x)) =
      evaluation k K G (H.affinePointsTarget f (CommAlgCat.of k K) a) (ofAdd x) := by
  rw [restrict_apply, evaluation_apply, evaluation_apply, coeff_map]
  exact rationalCharacterEval_characterRestrict _ _ _

theorem restrict_surjective [IsAlgClosed K]
    {Z T : CommGroupScheme (Spec (CommRingCat.of k))} (i : Z ⟶ T)
    (hT : IsTorus T.toGrp) (hi : IsClosedSubgroup (CommGroupScheme.groupHom i)) :
    Function.Surjective (restrict k K (CommGroupScheme.groupHom i)) := by
  have hs : IsSplitTorus (baseChanged k K T.toGrp) := by
    obtain ⟨E, hE, hA, hfin, _, hsplit⟩ := torusFiniteGaloisSplitting k T.toGrp hT
    let b : E →ₐ[k] K := IsAlgClosed.lift
    let : Algebra E K := b.toRingHom.toAlgebra
    let : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq' b.comp_algebraMap.symm
    exact hsplit.baseChange_fieldTower k E K T.toGrp
  have hr := characterLattice.precompose_surjective_of_closedSubgroup_splitTorus
    ((CommGroupScheme.baseChange (algebraBaseMap k K)).map i) hs (hi.baseChange _)
  intro x
  obtain ⟨y, hy⟩ := hr x.toAdd
  exact ⟨ofAdd y, congrArg ofAdd hy⟩
end Field

local notation "L" => AlgebraicClosure ℝ
variable (T : CommGroupScheme (Spec (CommRingCat.of ℝ)))

abbrev moduleOf := Multiplicative (rationalCharacters (baseChanged ℝ L T.toGrp))

/-- Geometric characters with the action of complex conjugation. -/
def geometricCharacters : Characters (moduleOf T) where
  τ := (rationalCharacters.galoisRepresentation ℝ L T.toGrp conjugation⁻¹).toAddMonoidHom.toMultiplicative
  involutive x := by
    have h := rationalCharacters.galoisRepresentation_self_inv ℝ L T.toGrp conjugation x.toAdd
    have hc : conjugation⁻¹ = conjugation := inv_eq_of_mul_eq_one_right conjugation_mul
    rw [hc, ← hc] at h
    exact congrArg ofAdd h

variable {T} (Z : CommGroupScheme (Spec (CommRingCat.of ℝ)))
  [LocallyOfFiniteType Z.X.hom] [IsAffineHom Z.X.hom] (hZ : IsMultiplicativeType Z.toGrp)
  (i : Z ⟶ T) (hT : IsTorus T.toGrp) (hi : IsClosedSubgroup (CommGroupScheme.groupHom i))

/-- The geometric characters of the ambient torus present those of the closed subgroup. -/
def torusPresentation (hT : IsTorus T.toGrp) (hi : IsClosedSubgroup (CommGroupScheme.groupHom i)) :
    Presentation (realCoordinates Z hZ) (moduleOf T) where
  source := geometricCharacters T
  r := restrict ℝ L (CommGroupScheme.groupHom i)
  onto := restrict_surjective ℝ L i hT hi
  equivariant x := by
    rw [realCoordinates_τ]
    exact congrArg ofAdd (rationalCharacters.characterRestrict_galoisRepresentation
      ℝ L (CommGroupScheme.groupHom i) conjugation⁻¹ x.toAdd)

theorem torusPresentation_inclusion (a : affinePoints Z.toGrp (CommAlgCat.of ℝ L))
    (x : rationalCharacters (baseChanged ℝ L T.toGrp)) :
    (torusPresentation Z hZ i hT hi).inclusion.incl a (ofAdd x) =
      Units.map closure.symm.toMonoidHom (evaluation ℝ L T.toGrp
        (affinePointsTarget Z.toGrp (CommGroupScheme.groupHom i) (CommAlgCat.of ℝ L) a) (ofAdd x)) := by
  change (realCoordinates Z hZ).eval a (restrict ℝ L (CommGroupScheme.groupHom i) (ofAdd x)) = _
  rw [realCoordinates_eval, evaluation_restrict]

end Langlands.Endoscopy.GeometricTransfer.RealPhase

namespace Langlands.Endoscopy.GeometricTransfer.KFrame
open SimultaneousTransfer RealPhase
variable {K : MW.KSpace} {p : K.points} (m : RegularModel (K.θ p.1) p.2)
  (hθ : FiniteGeometricOuterOrder (K.θ p.1)) (E : m.EnclosingTorus)

theorem enclosing_closed : IsClosedSubgroup (CommGroupScheme.groupHom E.j) := by
  apply IsClosedSubgroup.of_comp E.maximal.2.1
  rw [E.fac]
  have : IsAffineHom (K.family.component p.1).G.X.hom := (K.family.component p.1).reductive.isAffineHom
  obtain ⟨Z, i, hi, hc⟩ := endomorphismFixedSubgroup_isClosedRepresentable
    (adjointAt (K.θ p.1) p.2).hom
  rw [← m.represents.isoOfIsRepresentedBy_hom_comp hi]
  exact (IsClosedSubgroup.of_iso (m.represents.isoOfIsRepresentedBy hi)).comp hc

local instance : LocallyOfFiniteType m.full.X.hom := inferInstanceAs (LocallyOfFiniteType m.Z.X.hom)
local instance : IsAffineHom m.full.X.hom := m.affine

/-- Use the geometric characters of the enclosing maximal torus as generators. -/
def enclosingPresentation : Presentation (fullCoordinates m hθ) (moduleOf E.T) :=
  torusPresentation m.full (full_multiplicative m hθ) E.j E.maximal.1 (enclosing_closed m E)

local notation "P" => (enclosingPresentation m hθ E)
local notation "H" => (classSubgroup m hθ)

theorem exists_enclosing_variation (χ : H →* ℂˣ) :
    ∃ (x : (fullCoordinates m hθ).anti) (t : moduleOf E.T) (ht : (P).r t = x.val),
      ((P).variation x t ht).character.comp (H).subtype = χ := by
  obtain ⟨x, hx⟩ := classSign_surjective m hθ χ
  obtain ⟨t, ht⟩ := (P).onto x.val
  refine ⟨x, t, ht, ?_⟩
  rw [Presentation.character]
  exact hx

end Langlands.Endoscopy.GeometricTransfer.KFrame
