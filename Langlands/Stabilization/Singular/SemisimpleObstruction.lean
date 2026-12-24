import Langlands.Stabilization.Singular.RationalObstruction
import Langlands.Stabilization.Elliptic.AdelicFibre

/-! # Character orthogonality on semisimple elliptic classes -/

noncomputable section

open AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Singular

open GroupScheme Global Elliptic Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace SemisimpleDatum

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (r : SemisimpleDatum F G)

/-- Geometric class of the reference point in the inner form. -/
def geometricClass : GeometricClass F G := ConjClasses.mk r.geometricPoint

/-- Fixed dual points with the local lifting property. -/
abbrev parameters := Singular.kottwitzGroup r.hH r.hJ r.j

/-- Passage to their image in the component group. -/
def obstructionComponent : r.parameters →* r.obstructionGroup :=
  ((component (relativeAction r.hH r.hJ r.j)).comp r.parameters.subtype).codRestrict _
    (fun x => ⟨x.val, x.property, rfl⟩)

variable {hI : IsConnectedReductive r.I}
  (e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI))
  (E : AdelicEvaluations hI)

/-- The duality hypotheses used for rationality at the points of this fibre. -/
def FibreDuality : Prop :=
  AdelicDualityLaws E ∧ ∀ γA, r.InClass γA → ∃ L, r.KernelDualityLaws γA e E L

/-- Pull back the projected obstruction to the fixed points used in (9.6.4).
The same character must result on every representative. -/
def HasAdelicObstruction (a : AdelicClasses F G r.geometricClass) (ω : r.parameters →* ℂˣ) : Prop :=
  ∀ γA : AdelicGroupPoints F G, ConjClasses.mk γA = a.val →
    ∃ χ, r.HasObstruction e E γA χ ∧ χ.comp r.obstructionComponent = ω

end SemisimpleDatum

/-- Finiteness, descent to the adelic conjugacy class, and (9.6.4). -/
def SemisimpleObstructionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G) (hI : IsConnectedReductive r.I), IsSimplyConnected r.P →
    IsElliptic r.hH r.hJ r.j →
    Finite r.parameters ∧ Function.Bijective r.obstructionComponent ∧
    ∀ (e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI)),
    r.IsComponentComparison e → ∀ E, r.FibreDuality e E →
    ∀ a : AdelicClasses F G r.geometricClass, (∃! ω, r.HasAdelicObstruction e E a ω) ∧
      ∀ ω, r.HasAdelicObstruction e E a ω →
      (ω = 1 ↔ a ∈ Set.range (localize F G r.geometricClass)) ∧
      ∀ [Fintype r.parameters], (Fintype.card r.parameters : ℂ)⁻¹ * (∑ κ, (ω κ : ℂ)) =
        (Set.range (localize F G r.geometricClass)).indicator (fun _ => (1 : ℂ)) a

end Langlands.Stabilization.Singular
