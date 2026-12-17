import Langlands.GroupScheme.Loop.SpringerCentralizer
import Langlands.GroupScheme.SchemeActionStabilizer

/-! # Springer data specialized along a disc-valued point -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop.SpringerDatum

open FppfTorsor.TwistBaseChange ActionStabilizer

variable {k : CommRingCat.{u}} {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
    (b : SchemeAction G Z) (r : Spec (CommRingCat.of (PowerSeries k)) ⟶ S)
    (σ : Over.mk r ⟶ Z) (U : Z.left.Opens)

/-- Pull back the action and the regular open to the disc. The given disc point
becomes the reference section for the framed section condition. -/
def specialize : SpringerDatum ((baseChange r).obj G) where
  V := (Over.pullback r).obj Z
  action := letI := b; FppfTorsor.TwistBaseChange.action r G Z
  gamma := (point r Z (𝟙_ _)).symm (basePoint (Z := Over.mk r) _ ≫ σ)
  regular := pullback.fst Z.hom r ⁻¹ᵁ U

variable {r} {W : Over (Spec (CommRingCat.of (PowerSeries k)))}

theorem point_specialize :
    point r Z W (toUnit W ≫ (specialize b r σ U).gamma) =
      basePoint (Z := Over.mk r) W ≫ σ := by
  change point r Z W (toUnit W ≫ (point r Z (𝟙_ _)).symm _) = _
  rw [(Over.mapPullbackAdj r).homEquiv_naturality_left_symm, Equiv.apply_symm_apply,
    ← Category.assoc]
  exact congrArg (· ≫ σ) (map_basePoint (Z := Over.mk r) (toUnit W))

theorem point_specialize_smul (g : W ⟶ ((baseChange r).obj G).X)
    (z : W ⟶ (specialize b r σ U).V) :
    point r Z W (g • z) = b.act (baseChangePointsEquiv r G W g) (point r Z W z) := by
  let := b
  exact point_smul r G Z g z

/-- Invariance of a morphism survives specialization to the disc. -/
theorem specialize_invariant {χ : Z ⟶ C} (hi : b.hom ≫ χ = snd G.X Z ≫ χ) :
    (specialize b r σ U).Invariant ((Over.pullback r).map χ) := by
  intro W g z
  apply (point r C W).injective
  erw [point_map r χ (g • z), point_map r χ z, point_specialize_smul b σ U]
  unfold SchemeAction.act
  rw [Category.assoc, hi, lift_snd_assoc]

/-- The invariant fibre after specialization is given on the original target
by equality with the pullback of the invariant of the disc point. -/
theorem specialize_fibre_iff (χ : Z ⟶ C) (z : W ⟶ (specialize b r σ U).V) :
    z ≫ (Over.pullback r).map χ = toUnit W ≫ (specialize b r σ U).gamma ≫ (Over.pullback r).map χ ↔
      point r Z W z ≫ χ = basePoint (Z := Over.mk r) W ≫ σ ≫ χ := by
  rw [← (point r C W).injective.eq_iff]
  erw [← Category.assoc (toUnit W), point_map r χ z, point_map r χ,
    point_specialize b σ U, Category.assoc _ σ χ]

/-- An integral invariant and a section of the invariant morphism give the
reference point by composition, as for the Kostant section. -/
theorem specialize_section_iff (χ : Z ⟶ C) (ε : C ⟶ Z) (hε : ε ≫ χ = 𝟙 C)
    (a : Over.mk r ⟶ C) (z : W ⟶ (specialize b r (a ≫ ε) U).V) :
    z ≫ (Over.pullback r).map χ =
      toUnit W ≫ (specialize b r (a ≫ ε) U).gamma ≫ (Over.pullback r).map χ ↔
      point r Z W z ≫ χ = basePoint (Z := Over.mk r) W ≫ a := by
  rw [specialize_fibre_iff, Category.assoc a, hε, Category.comp_id]

end Langlands.GroupScheme.Loop.SpringerDatum
