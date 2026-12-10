import Langlands.Geometry.EtaleFrobeniusStalkScalars
import Langlands.Geometry.EtaleProductRingPowerReduction
import Langlands.Geometry.EtaleSmoothProperPurity
import Langlands.LinearAlgebra.IntertwiningEigenvalues

/-! # Pointwise purity of positive reductions at a coefficient factor -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleSmoothProperPurity

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Functor
open _root_.CategoryTheory.Limits Opposite
open EtaleCohomologyAction EtaleDerivedSections EtaleInverseImage
open EtaleFrobeniusCorrespondenceLefschetz EtaleProductRingProjection
open Langlands.Cohomology.PowerReductionRefinement Langlands.LinearAlgebra
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

variable {ι : Type u} [DecidableEq ι] (A : ι → Type u) [∀ i, CommRing (A i)] (l : ι)

set_option hygiene false in
local notation "R" => (∀ i, A i)
set_option hygiene false in
local notation "O" => A l
set_option hygiene false in
local notation "ev" => Pi.evalRingHom A l

/-- Purity through a coefficient factor passes to its positive power
reductions because the inverse-limit Frobenius maps at fixed points are
conjugate after extending scalars to the coefficient field. -/
theorem isPointwisePure_factorPowerReduction
    {k Ω : Type u} [Field k] [Finite k] [Field Ω] {X₀ X : Scheme.{u}}
    (f₀ : X₀ ⟶ Spec (.of k)) (pr : X ⟶ X₀) (s : X ⟶ Spec (.of Ω))
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R) (π : O)
    {m e : ℕ} (he : 0 < e) (hπ : Associated (m : O) (π ^ e))
    (hL : IsPowerCokernelSystem (m : R) L id) (Λ : Type u) [Field Λ] [Algebra O Λ]
    (w : ℤ) :
    letI : Algebra R Λ := ((algebraMap O Λ).comp ev).toAlgebra
    IsPointwisePure f₀ pr s L Λ w →
      IsPointwisePure f₀ pr s
        ((show Monotone Nat.succ from fun _ _ h => Nat.succ_le_succ h).functor.op ⋙
          refinedPowerSystem π (L ⋙ sheafExtendScalars ev X₀)) Λ w := by
  let : Algebra R Λ := ((algebraMap O Λ).comp ev).toAlgebra
  let : Algebra R O := (ev).toAlgebra
  let : IsScalarTower R O Λ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro hPure j hj Fj hFj hs
  dsimp only
  intro y ι' z hz
  let : Algebra Λ ℂ := ι'.toAlgebra
  let Ωs := Spec (.of Ω)
  let H := pointCoefficient R pr (𝟙 X) y.1 ⋙ sections Ωs R
  let H' := pointCoefficient O pr (𝟙 X) y.1 ⋙ sections Ωs O
  let ξ : sheafExtendScalars ev X₀ ⋙ H' ≅ H ⋙ ModuleCat.extendScalars ev :=
    pointSectionsFactorProjectionIso pr (𝟙 X) y.1 A l
  let T : H ⟶ H := whiskerRight (pointFrobenius f₀ pr Fj j hFj (𝟙 X) y.1 y.2.2 R) (sections Ωs R)
  let T' : H' ⟶ H' :=
    whiskerRight (pointFrobenius f₀ pr Fj j hFj (𝟙 X) y.1 y.2.2 O) (sections Ωs O)
  obtain ⟨eH, hH⟩ := factorPowerReductionLimit_intertwines A l L π he hπ hL H H' ξ T T'
    (fun G => pointSectionsFactorProjectionIso_frobenius f₀ pr Fj j hFj (𝟙 X) y.1 y.2.2 A l G)
  rw [localOperator_eq_pointFrobenius] at hz
  apply hPure j hj Fj hFj hs y ι' z
  rw [localOperator_eq_pointFrobenius]
  exact (hasEigenvalue_iteratedBaseChange_iff (F := Λ) eH.toLinearEquiv
    (fun x => congrArg (fun t => t ((1 : O) ⊗ₜ[R] x)) hH) z).mpr hz

end Langlands.Geometry.EtaleSmoothProperPurity
