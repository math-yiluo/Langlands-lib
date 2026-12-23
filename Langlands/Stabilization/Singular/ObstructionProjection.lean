import Langlands.Stabilization.Singular.RelativeLattice
import Langlands.Stabilization.Singular.DerivedObstruction
import Langlands.Endoscopy.LocalDuality.FixedDualPullbackContinuity

/-! # Projection to the locally liftable components and variation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Elliptic Global Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SemisimpleDatum

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} (r : SemisimpleDatum F G)

/-- The components represented by locally liftable points of the fixed quotient. -/
def obstructionGroup : Subgroup (Components (relativeAction r.hH r.hJ r.j)) :=
  (kottwitzGroup r.hH r.hJ r.j).map (component (relativeAction r.hH r.hJ r.j))

/-- Character group in which the projected obstruction takes values. -/
abbrev ObstructionCharacters := r.obstructionGroup →* ℂˣ

variable {hI : IsConnectedReductive r.I}
  (e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI))

/-- The component comparison is induced by the map on fundamental groups over `J`. -/
def IsComponentComparison : Prop :=
  ∃ (l : r.I ⟶ r.H) (L : (centreAction hI).Equiv (relativeAction r.hH r.hJ r.j)),
    l ≫ r.j = r.i ≫ r.p ∧
    (∀ x, (L x).val = fundamentalGroupMap F (AlgebraicClosure F) r.I r.H hI r.hH l x) ∧
    ∀ z, e (component (relativeAction r.hH r.hJ r.j) z) =
      component (centreAction hI) (fixedDualPullback L.toIntertwiningMap z)

/-- Restriction of characters along the inclusion in §6.5. -/
def obstructionProjection : ComponentCharacters hI →* r.ObstructionCharacters where
  toFun o := o.comp (e.toMonoidHom.comp r.obstructionGroup.subtype)
  map_one' := rfl
  map_mul' _ _ := rfl

variable (E : AdelicEvaluations hI)

/-- The image of the first obstruction by (6.5.1). -/
def HasObstruction (γA : AdelicGroupPoints F G) (χ : r.ObstructionCharacters) : Prop :=
  ∃ o, r.HasDerivedObstruction E γA o ∧ r.obstructionProjection e o = χ

/-- The image of the difference invariant by (6.5.1). -/
def HasInvariant (γA γB : AdelicGroupPoints F G) (χ : r.ObstructionCharacters) : Prop :=
  ∃ v, r.HasDerivedInvariant E γA γB v ∧ r.obstructionProjection e v = χ

end SemisimpleDatum

/-- Projection of the transporter obstruction, with its variation law. -/
def ObstructionProjectionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G) (hI : IsConnectedReductive r.I), IsSimplyConnected r.P →
    (∃! e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI),
      r.IsComponentComparison e) ∧
    ∀ (e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI)),
    r.IsComponentComparison e → ∀ (E : AdelicEvaluations hI), AdelicDualityLaws E →
      ∀ γA, r.InClass γA → (∃! χ, r.HasObstruction e E γA χ) ∧
        (r.MeetsByDerived γA → r.HasObstruction e E γA 1) ∧
        ∀ γB, r.InClass γB → (∃! v, r.HasInvariant e E γA γB v) ∧
          ∀ χ χ' v, r.HasObstruction e E γA χ → r.HasObstruction e E γB χ' →
            r.HasInvariant e E γA γB v → χ' = χ * v

end Langlands.Stabilization.Singular
