import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallExpVolume
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallMeasures

/-! # Cartan transport of exponential Haar measures -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.Archimedean Langlands.LinearLieGroup Langlands.Shimura
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open private daggerNilradicalEquiv from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalGrowth
open private nilradicalLieInclusion from Langlands.Representation.RealReductive.ParabolicNilradicalExpChart

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  (P : ParabolicPair R) {d : ℕ} (b : Module.Basis (Fin d) ℝ P.nilradical)

/-- The differential of Cartan from one nilradical to the other. -/
def cartanLinear : P.nilradical ≃ₗ[ℝ] P.oppositePair.nilradical :=
  (daggerNilradicalEquiv P).trans (LinearEquiv.neg ℝ)

theorem cartanLinear_coe (X : P.nilradical) :
    (cartanLinear P X : 𝔸) = -R.dagger X := rfl

/-- Basis on the opposite nilradical transported by the differential of Cartan. -/
def cartanBasis : Module.Basis (Fin d) ℝ P.oppositePair.nilradical := b.map (cartanLinear P)

theorem cartan_expChart (x : Fin d → ℝ) :
    R.cartan (expChart P b x : G) = (expChart P.oppositePair (cartanBasis P b) x : G) := by
  let X := b.equivFun.symm x
  let Y := nilradicalLieInclusion P X
  have he : R.cartan (R.exp Y) = (R.exp (R.daggerLie Y))⁻¹ := by
    apply R.isEmbedding.injective
    rw [R.toUnits_cartan, R.cartanUnits_apply, map_inv, inv_inj]
    apply Units.ext
    rw [AlgebraInvolution.units_val, R.coe_toUnits_exp, involution_apply_exp, R.coe_toUnits_exp,
      R.coe_daggerLie]
  change R.cartan (R.exp Y) = (P.oppositePair.nilradicalExpHomeomorph
    ((cartanBasis P b).equivFun.symm x) : G)
  rw [cartanBasis, Module.Basis.map_equivFun, he, ← R.exp_neg]
  rfl

variable [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  [MeasurableSpace P.oppositePair.nilradicalSubgroup] [BorelSpace P.oppositePair.nilradicalSubgroup]

theorem map_expVolume_cartan (c : P.nilradicalSubgroup → P.oppositePair.nilradicalSubgroup)
    (hc : Continuous c) (he : ∀ n, (c n : G) = R.cartan n.val) :
    (expVolume P b).map c = expVolume P.oppositePair (cartanBasis P b) := by
  have hf : c ∘ expChart P b = expChart P.oppositePair (cartanBasis P b) := by
    funext x
    exact Subtype.ext ((he _).trans (cartan_expChart P b x))
  rw [expVolume, Measure.map_map hc.measurable (expChart P b).measurable, hf]
  rfl

namespace Refines

variable {P Q L : ParabolicPair R} {w : WeylLift P Q} {T : ParabolicPair L.zeroLevi}
  [MeasurableSpace T.nilradicalSubgroup] [BorelSpace T.nilradicalSubgroup]
  [MeasurableSpace T.oppositePair.nilradicalSubgroup] [BorelSpace T.oppositePair.nilradicalSubgroup]
  [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]

theorem reverse_expVolume (h : Refines Q L T) (h' : Refines P L T.oppositePair) (hw : w.rep = 1)
    (b : Module.Basis (Fin d) ℝ T.nilradical) (r : ENNReal) :
    h.reverseMeasure h' hw (r • expVolume T b) = h'.quotientMeasure h.twice (inverse_rep hw)
      (r • expVolume T.oppositePair (cartanBasis T b)) := by
  have hc : Continuous (cartanEquiv T) := (cartanEquiv T).continuous
  rw [h.reverseMeasure_eq h' hw, Measure.map_smul _ hc.measurable.aemeasurable,
    map_expVolume_cartan T b _ hc (fun _ => rfl)]

end Refines

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
