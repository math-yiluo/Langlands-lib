import Langlands.Stabilization.Singular.KernelDuality

/-! # The obstruction to rationality of an adelic conjugacy class -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Singular

open GroupScheme Global Elliptic Endoscopy Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Kottwitz, Theorem 6.6, and constancy of the projected obstruction on the
full adelic orbit, under the indicated cohomological duality hypotheses. -/
def RationalObstructionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G) (hI : IsConnectedReductive r.I), IsSimplyConnected r.P →
    ∀ (e : Components (relativeAction r.hH r.hJ r.j) ≃* Components (centreAction hI)),
    r.IsComponentComparison e → ∀ (E : AdelicEvaluations hI), AdelicDualityLaws E →
    ∀ γA, r.InClass γA → ∀ (L : r.PlaceEvaluations), r.KernelDualityLaws γA e E L →
      (∃! χ, r.HasObstruction e E γA χ) ∧
      (r.HasObstruction e E γA 1 ↔ SemisimpleDatum.MeetsRational γA) ∧
      ∀ k : AdelicGroupPoints F G, r.HasInvariant e E γA (k * γA * k⁻¹) 1 ∧
        ∀ χ, r.HasObstruction e E (k * γA * k⁻¹) χ ↔ r.HasObstruction e E γA χ

end Langlands.Stabilization.Singular
