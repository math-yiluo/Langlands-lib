import Langlands.Representation.RealReductive.Vogan.ThetaParabolic
import Langlands.Representation.RealReductive.Vogan.CoinductionDerivedTensor

/-! # The finite tensor identity for the two cohomological induction steps -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean HarishChandraPair
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace VoganThetaParabolic

variable (Q : VoganThetaParabolic R)

theorem intermediateTangent_one {γ : ℝ → Q.levi.group.maximalCompact} {a : R.complexLieAlgebra}
    (h : Q.intermediatePair.IsTangent γ a) : γ 0 = 1 := by
  have hT : R.IsPairTangent (fun t => Q.levi.compactInclusion (γ t)) a := h
  have hγ : Q.levi.compactInclusion (γ 0) = 1 := hT.1
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun k : R.maximalCompact => (k : G)) hγ

theorem intermediateTangent_inv {γ : ℝ → Q.levi.group.maximalCompact} {a : R.complexLieAlgebra}
    (h : Q.intermediatePair.IsTangent γ a) :
    Q.intermediatePair.IsTangent (fun t => (γ t)⁻¹) (-a) := by
  change R.IsPairTangent (fun t => Q.levi.compactInclusion ((γ t)⁻¹)) (-a)
  simpa only [map_inv] using R.isPairTangent_inv
    (show R.IsPairTangent (fun t => Q.levi.compactInclusion (γ t)) a from h)

/-- Restriction of an ambient coefficient to the parabolic pair. -/
abbrev restrictCoefficient (F : ModuleRep.{v, u, w} R.harishChandraPair) :
    ModuleRep.{v, u, w} Q.parabolicPair :=
  (F.restrictAlong Q.zuckermanMap Q.zuckermanMap_isGeometric).restrictAlong
    Q.coinductionMap Q.coinductionMap_isGeometric

/-- Tensoring by a finite-dimensional ambient coefficient commutes with the
two cohomological induction steps from an already twisted coefficient. -/
def ThetaParabolicTensorStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (Q : VoganThetaParabolic R) (n : ℕ)
    (V : ModuleRep.{v, u, w} Q.parabolicPair) (X F : ModuleRep.{v, u, w} R.harishChandraPair)
    [FiniteDimensional ℂ F.Space],
    IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap n V X →
      IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap n
        (V.tensorProduct (Q.restrictCoefficient F) (fun _ _ h => Q.intermediateTangent_one h))
        (X.tensorProduct F (fun _ _ h => (show R.IsPairTangent _ _ from h).1))

theorem thetaParabolicTensor : ThetaParabolicTensorStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R Q n V X F _ h
  obtain ⟨C, c, hc, hX⟩ := h
  let E := F.restrictAlong Q.zuckermanMap Q.zuckermanMap_isGeometric
  have hOneK : ∀ γ a, R.harishChandraPair.IsTangent γ a → γ 0 = 1 := fun _ _ h => h.1
  have hInvK : ∀ γ a, R.harishChandraPair.IsTangent γ a →
      R.harishChandraPair.IsTangent (fun t => (γ t)⁻¹) (-a) := fun _ _ h => R.isPairTangent_inv h
  have hOneB : ∀ γ a, Q.intermediatePair.IsTangent γ a → γ 0 = 1 :=
    fun _ _ h => Q.intermediateTangent_one h
  have hInvB : ∀ γ a, Q.intermediatePair.IsTangent γ a →
      Q.intermediatePair.IsTangent (fun t => (γ t)⁻¹) (-a) := fun _ _ h => Q.intermediateTangent_inv h
  refine ⟨C.tensorProduct E hOneB, c.rTensor E.Space, ?_, ?_⟩
  · exact coinductionTensor _ _ _ _ Q.parabolicPair Q.intermediatePair Q.coinductionMap V C E c
      (fun _ _ h => hOneB _ _ h) hOneB (fun _ _ h => hInvB _ _ h) hInvB hc
  · exact coinductionDerivedTensor _ _ _ _ Q.intermediatePair R.harishChandraPair Q.zuckermanMap
      Q.zuckermanMap_isGeometric n C X F hOneB hOneK hInvB hInvK hX

#check ThetaParabolicTensorStatement

end VoganThetaParabolic
end Langlands.RealReductive
