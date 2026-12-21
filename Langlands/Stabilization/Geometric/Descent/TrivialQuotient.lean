import Langlands.Stabilization.Geometric.Descent.Weights
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Reductive.PerfectFieldSemisimpleRadicalProof
import Langlands.Geometry.Building.DepthZero.GeneralLinear.CentralizerZero

/-! # Descent with trivial central data -/

noncomputable section

universe u

open _root_.AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.TorusExistence Langlands.Global

namespace Langlands.Stabilization.Geometric.Descent.TrivialQuotient

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

theorem subsingleton_points (T : Over (Spec (CommRingCat.of F))) :
    Subsingleton (T ⟶ (trivialTorus F).toGrp.X) :=
  (splitTorus.pointsEquiv PEmpty T).injective.subsingleton

theorem induced (F : Type u) [Field F] : IsInducedTorus (trivialTorus F) :=
  Geometry.Building.GeneralLinearParahoric.isInducedTorus_of_isSplitTorus _
    (isSplitTorus_splitTorus PEmpty)

theorem range_eq_bot : SubgroupFunctor.range (trivialTorusHom G) = ⊥ := by
  rw [trivialTorusHom, SubgroupFunctor.range_iso_comp, range_kernelUnit]

theorem central : IsCentral (trivialTorusHom G) := by
  rw [isCentral_iff_range_le_center, range_eq_bot]
  intro T
  exact (bot_le : (⊥ : Subgroup (T ⟶ G.X)) ≤ (center G).carrier T)

/-- The identity map realizes the quotient by the rank-zero split torus. -/
theorem quotient (hG : IsConnectedReductive G) :
    CentralQuotient (trivialTorusHom G) (𝟙 G) := by
  let := hG.isAffineHom
  refine ⟨induced F, isClosedSubgroup_trivialTorusHom G, central, ?_, hG, hG⟩
  rw [range_eq_bot]
  exact PerfectFieldSemisimpleRadical.isFppfQuotient_id G

theorem stabilizers (x : rationalPoints G) (L : Type u) [Field L] [Algebra F L] :
    Nat.card (classStabilizer central x) = 1 ∧ Nat.card (extendedClassStabilizer central x L) = 1 := by
  let : Subsingleton (rationalPoints (trivialTorus F).toGrp) := subsingleton_points _
  exact ⟨Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩,
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩⟩

section Adelic

variable [NumberField F]

/-- The only continuous adelic central character on the trivial torus. -/
def character (F : Type u) [Field F] [NumberField F] :
    AdelicGroupPoints F (trivialTorus F).toGrp →ₜ* ℂˣ := 1

theorem character_unique (χ : AdelicGroupPoints F (trivialTorus F).toGrp →ₜ* ℂˣ) :
    χ = character F := by
  let : Subsingleton (AdelicGroupPoints F (trivialTorus F).toGrp) := subsingleton_points _
  ext x
  rw [Subsingleton.elim x 1, map_one, map_one]

theorem character_principal (x : RationalGroupPoints F (trivialTorus F).toGrp) :
    character F (AdelicGroupPoints.rational F (trivialTorus F).toGrp x) = 1 := rfl

theorem character_unitary (x : AdelicGroupPoints F (trivialTorus F).toGrp) :
    ‖(character F x : ℂ)‖ = 1 := by
  change ‖((1 : ℂˣ) : ℂ)‖ = 1
  simp

theorem levels (K : Levels G) : quotientLevels (𝟙 G) K = K := by
  funext v
  have hid : G.affinePointsTarget (𝟙 G) (placeCompletion F v) = MonoidHom.id _ := by
    ext x
    rw [affinePointsTarget_apply, Grp.id_hom_hom, Category.comp_id]
    rfl
  rw [quotientLevels, hid, Subgroup.map_id]

end Adelic

end Langlands.Stabilization.Geometric.Descent.TrivialQuotient
