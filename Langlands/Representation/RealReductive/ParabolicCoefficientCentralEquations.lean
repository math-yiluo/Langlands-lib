import Langlands.Representation.RealReductive.CofiniteCentralSpecialization
import Langlands.Representation.RealReductive.ParabolicCenterTransfer
import Langlands.Representation.RealReductive.RealParabolicCenterProjectionFinite
import Langlands.Representation.RealReductive.SmoothScalarRightAction

/-! # A common cofinite central annihilator for parabolic coefficients -/

noncomputable section

set_option autoImplicit false

open scoped ContDiff Manifold TensorProduct
open Langlands.Algebra.UniversalEnveloping

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

namespace Langlands.RealReductive.ParabolicPair

open private leviCenter from Langlands.Representation.RealReductive.ZeroLeviCenterFiniteness

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local instance coefficientEquationsNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance coefficientEquationsNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance coefficientEquationsExpCharts :
    ChartedSpace P.zeroLevi.lieAlgebra P.zeroLeviSubgroup := P.zeroLevi.expChartedSpace

local notation "M" => P.zeroLevi
local notation "S" => P.zeroLevi.smoothScalarFunctions
local notation "D" => P.zeroLevi.smoothScalarRightEnveloping
local notation "ZG" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)
local notation "ZM" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.zeroLevi.complexLieAlgebra)

/-- Real parabolic Lie covariance transfers an ambient infinitesimal character
to a common cofinite ideal annihilating the entire image in smooth Levi functions. -/
def ParabolicCoefficientCentralEquationsStatement : Prop :=
  ∀ (hz : ZeroLeviLieAlgebraStatement.{u, v}) (ν : P.ComplexDual)
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ), HasSpecifiedInfinitesimalCharacter R dV χ →
    ∀ L : V →ₗ[ℂ] S,
      (∀ (X : (M).lieAlgebra) y m,
        HasDerivAt (fun t : ℝ => (L y : P.zeroLeviSubgroup → ℂ) (m * (M).exp (t • X)))
          ((L (dV ((1 : ℂ) ⊗ₜ[ℝ] P.zeroLeviLieMap hz X) y) : P.zeroLeviSubgroup → ℂ) m) 0) →
      (∀ X : R.lieAlgebra, (X : 𝔸) ∈ P.nilradical →
        ∀ y, L (dV ((1 : ℂ) ⊗ₜ[ℝ] X) y) = 0) →
      (∀ X : P.splitPart, ∀ y,
        L (dV ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap X) y) = (ν X + (P.rho X : ℂ)) • L y) →
      ∃ J : Ideal (M).envelopingCenter, Module.Finite ℂ ((M).envelopingCenter ⧸ J) ∧
        ∀ z ∈ J, ∀ y, D z.val (L y) = 0

set_option maxHeartbeats 600000 in
theorem parabolicCoefficientCentralEquations :
    ParabolicCoefficientCentralEquationsStatement.{u, v, w} P := by
  intro hz ν V _ _ dV χ hχ L hder hN hSplit
  obtain ⟨p, hpfin, hp⟩ := P.realParabolicCenterProjectionFinite
  have hM (X : (M).lieAlgebra) (y : V) :
      L (dV ((1 : ℂ) ⊗ₜ[ℝ] P.zeroLeviLieMap hz X) y) =
        (M).smoothScalarRightLieAction ((1 : ℂ) ⊗ₜ[ℝ] X) (L y) := by
    rw [(M).smoothScalarRightLieAction_real]
    apply Subtype.ext
    funext g
    exact (hder X y g).unique ((M).hasDerivAt_smoothScalarRightDerivative X (L y) g)
  let s : leviCenter P →ₐ[ℂ] ZM := P.leviCenterSpecialization hz ν
  let c : ZG →ₐ[ℂ] ZM := s.comp p
  have hsurj : Function.Surjective s := P.leviCenterSpecialization_surjective hz ν
  have hs : s.Finite := AlgHom.Finite.of_surjective s hsurj
  have hcenter := P.parabolicCenterTransfer hz ν p hp dV (M).smoothScalarRightLieAction
    L hN hM hSplit χ hχ
  let J := centralSpecializationIdeal c χ
  let act : ZM →ₐ[ℂ] Module.End ℂ S := (D).comp (ZM).val
  have hspan : ∀ a : ZG, ∀ y, act (c a) (L y) = χ a • L y :=
    hcenter
  obtain ⟨hfin, hJ⟩ := cofiniteCentralSpecialization.{u, v} c (hs.comp hpfin) χ
  refine ⟨J, hfin, ?_⟩
  intro z hz' y
  exact hJ act (L y) (fun a => hspan a y) z hz'

end Langlands.RealReductive.ParabolicPair
