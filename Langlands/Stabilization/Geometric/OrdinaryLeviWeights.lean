import Langlands.Stabilization.Geometric.LeviRearrangement
import Langlands.Stabilization.Coefficient.Global

/-! # Global coefficients for the ordinary Levi rearrangement -/

noncomputable section

universe u v w r s

namespace Langlands.Stabilization.Geometric

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient

/-- Realization of one elliptic pair in terms of the global matrix data.
The two kernel ratios agree by the global Levi descent input. -/
structure OrdinaryLeviWeights (F : Type) [Field F] [NumberField F] (X : LeviPairOrbit.{r}) where
  W : Type s
  [grp : Group W]
  [top : TopologicalSpace W]
  G : MatrixLGroup W
  R : MatrixLGroup W
  D : StandardEndoscopicDatum G
  E : StandardEndoscopicDatum R
  A : GlobalData F D
  B : GlobalData F E
  outG : D.Out ≃ X.outer.group
  outR : E.Out ≃ X.restrict.ker
  centerG : barredCentreOrder D = X.centerG
  centerR : barredCentreOrder E = X.centerR
  kernelG : k A = X.kernelRatio
  descent : k A = k B

attribute [instance] OrdinaryLeviWeights.grp OrdinaryLeviWeights.top

/-- The three coefficients for a single pair and Lemma 10.2 with global
Arthur coefficients, in ordinary endoscopy. -/
def OrdinaryLeviWeightsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F],
    (∀ (X : LeviPairOrbit.{r}) (T : OrdinaryLeviWeights.{r,s} F X),
      (arthurCoefficient T.A : ℂ) = X.groupCoefficient ∧
      (arthurCoefficient T.B : ℂ) = X.leviCoefficient ∧
      (iLevi T.D T.E : ℂ) = X.extensionCoefficient) ∧
    ∀ {P : Type u} {I : Type v} {J : Type w} (π : I → P) (ρ : J → P)
      (X : P → LeviPairOrbit.{r}) (T : ∀ p, OrdinaryLeviWeights.{r,s} F (X p)),
      OrbitLabels π (fun p => (X p).Left) → OrbitLabels ρ (fun p => (X p).Right) →
      OrbitRearrangement π ρ
        (fun p => (arthurCoefficient (T p).A : ℂ) * (X p).prime.ratio)
        (fun p => (X p).ambient.ratio * (arthurCoefficient (T p).B : ℂ) *
          (iLevi (T p).D (T p).E : ℂ))

end Langlands.Stabilization.Geometric
