import Langlands.Representation.RealReductive.CompactCartanLowestWedge
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.PairCompatibleProof
import Langlands.Representation.RealReductive.HarishChandraModule
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The group action on the complex adjoint exterior powers -/

noncomputable section

open scoped TensorProduct Matrix.Norms.Operator
open Langlands.Archimedean

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "L" => R.complexLieAlgebra

/-- The exterior power of the complex adjoint action of the group. -/
def exteriorAdjoint (q : ℕ) : Representation ℂ G (⋀[ℂ]^q L) where
  toFun g := exteriorPower.map q (R.complexAdjointUnits g : Module.End ℂ L)
  map_one' := by
    rw [map_one, Units.val_one]
    exact exteriorPower.map_id
  map_mul' g h := by
    rw [map_mul, Units.val_mul]
    exact exteriorPower.map_comp (R.complexAdjointUnits h : Module.End ℂ L)
      (R.complexAdjointUnits g : Module.End ℂ L)

/-- The Lie action on an adjoint exterior power is covariant under the group action. -/
theorem exteriorAdjoint_lie (q : ℕ) (g : G) (X : L) (w : ⋀[ℂ]^q L) :
    R.exteriorAdjoint q g (R.exteriorAdjointLieHom q X w) =
      R.exteriorAdjointLieHom q (R.complexAdjoint g X) (R.exteriorAdjoint q g w) := by
  let B := (R.complexAdjointUnits g : Module.End ℂ L)
  let ad := LieAlgebra.ad ℂ L
  have h : B ∘ₗ ad X = ad (R.complexAdjoint g X) ∘ₗ B := by
    refine LinearMap.ext fun Y => ?_
    exact (R.complexAdjoint g).map_lie X Y
  exact LinearMap.congr_fun (exteriorPower_map_comp_derivation q B _ _ h) w

/-- Every linear coefficient of the group action on an adjoint exterior power is continuous. -/
theorem continuous_exteriorAdjoint_coefficient (q : ℕ) (w : ⋀[ℂ]^q L)
    (ℓ : Module.Dual ℂ (⋀[ℂ]^q L)) : Continuous fun g => ℓ (R.exteriorAdjoint q g w) := by
  have hw : w ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ q)) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, rfl⟩ := hw
    let b := Module.finBasis ℂ L
    let Φ := (ℓ.compAlternatingMap (exteriorPower.ιMulti ℂ q)).toMultilinearMap
    have hexpand (a : Fin q → L) :
        Φ a = ∑ j : Fin q → Fin (Module.finrank ℂ L),
          (∏ i, b.coord (j i) (a i)) * Φ (fun i => b (j i)) := by
      calc
        Φ a = Φ (fun i => ∑ j, b.coord j (a i) • b j) :=
          congrArg Φ (funext fun i => (b.sum_repr (a i)).symm)
        _ = _ := by
          rw [Φ.map_sum]
          simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
    have heq (g : G) : ℓ (R.exteriorAdjoint q g (exteriorPower.ιMulti ℂ q x)) =
        Φ (fun i => R.complexAdjoint g (x i)) := by
      change ℓ (exteriorPower.map q _ (exteriorPower.ιMulti ℂ q x)) = _
      rw [exteriorPower.map_apply_ιMulti]
      rfl
    rw [show (fun g : G => ℓ (R.exteriorAdjoint q g (exteriorPower.ιMulti ℂ q x))) =
        (fun g => ∑ j : Fin q → Fin (Module.finrank ℂ L),
          (∏ i, b.coord (j i) (R.complexAdjoint g (x i))) * Φ (fun i => b (j i))) from
      funext fun g => (heq g).trans (hexpand _)]
    exact continuous_finsetSum _ fun j _ =>
      (continuous_finsetProd _ fun i _ =>
        R.continuous_apply_complexAdjoint (b.coord (j i)) (x i)).mul continuous_const
  | zero =>
    simpa only [map_zero] using (continuous_const : Continuous fun _ : G => (0 : ℂ))
  | add w z _ _ hw hz =>
    simp only [map_add]
    exact hw.add hz
  | smul c w _ hw =>
    simp only [map_smul, smul_eq_mul]
    exact continuous_const.mul hw

private theorem hasDerivAt_complexAdjointUnits_exp_coefficient
    (X : R.lieAlgebra) (Y : L) (φ : Module.Dual ℂ L) :
    HasDerivAt (fun t : ℝ => φ ((R.complexAdjointUnits (R.exp (t • X)) : Module.End ℂ L) Y))
      (φ ⁅(1 : ℂ) ⊗ₜ[ℝ] X, Y⁆) 0 := by
  let b := Module.finBasis ℂ L
  let e := LinearMap.toMatrixAlgEquiv b
  let D := LieAlgebra.ad ℂ L ((1 : ℂ) ⊗ₜ[ℝ] X)
  let F := (φ.comp (LinearMap.applyₗ (R := ℂ) Y)).comp e.symm.toLinearMap
  have heq (t : ℝ) :
      e (R.complexAdjointUnits (R.exp (t • X)) : Module.End ℂ L) =
        NormedSpace.exp (t • e D) := by
    rw [R.complexAdjointUnits_exp]
    change LinearMap.toMatrix b b (expAd L ((1 : ℂ) ⊗ₜ[ℝ] (t • X))) = _
    rw [toMatrix_expAd]
    have ht : (1 : ℂ) ⊗ₜ[ℝ] (t • X) = (t : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
      congr 1
    rw [ht, map_smul, map_smul]
    rfl
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (e D) 0
  rw [zero_smul, NormedSpace.exp_zero, mul_one] at h
  have hFd := (F.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have hfun (t : ℝ) : φ ((R.complexAdjointUnits (R.exp (t • X)) : Module.End ℂ L) Y) =
      F (NormedSpace.exp (t • e D)) := by
    rw [← heq t]
    simp [F]
  have hvalue : F (e D) = φ ⁅(1 : ℂ) ⊗ₜ[ℝ] X, Y⁆ := by
    simp [F, D, LieAlgebra.ad_apply]
  change HasDerivAt (fun t : ℝ => F (NormedSpace.exp (t • e D))) (F (e D)) 0 at hFd
  simp_rw [hfun]
  simpa only [hvalue] using hFd

/-- Along a group exponential, the derivative of an exterior adjoint coefficient is
the coefficient of the derivation action of the complexified Lie algebra. -/
theorem hasDerivAt_exteriorAdjoint_exp_coefficient (q : ℕ) (X : R.lieAlgebra)
    (w : ⋀[ℂ]^q L) (ℓ : Module.Dual ℂ (⋀[ℂ]^q L)) :
    HasDerivAt (fun t : ℝ => ℓ (R.exteriorAdjoint q (R.exp (t • X)) w))
      (ℓ (R.exteriorAdjointLieHom q ((1 : ℂ) ⊗ₜ[ℝ] X) w)) 0 := by
  let g (t : ℝ) : Module.End ℂ L := R.complexAdjointUnits (R.exp (t • X))
  have hg0 : g 0 = 1 := by simp [g]
  exact hasDerivAt_exteriorPower_map q g _ hg0
    (fun Y φ => R.hasDerivAt_complexAdjointUnits_exp_coefficient X Y φ) w ℓ

private theorem complexAdjointUnits_coe_maximalCompact (k : R.maximalCompact) :
    (R.complexAdjointUnits (k : G) : Module.End ℂ L) = R.harishChandraPair.ad k := by
  refine TensorProduct.AlgebraTensorModule.ext fun a X => ?_
  rfl

/-- The compact restriction of the adjoint exterior power and the exterior derivation
action satisfy the Harish-Chandra pair axioms. -/
theorem isGKModule_exteriorAdjoint (q : ℕ) :
    R.IsGKModule ((R.exteriorAdjoint q).comp R.maximalCompact.subtype)
      (R.exteriorAdjointLieHom q) := by
  let P := R.harishChandraPair
  have hP := R.harishChandraPair_isCompatible
  refine ⟨?_, fun w ℓ => ?_, fun γ X hγ w ℓ => ?_, fun k X w => ?_⟩
  · intro w
    unfold FiniteVectors.IsFiniteVector
    infer_instance
  · exact (R.continuous_exteriorAdjoint_coefficient q w ℓ).comp continuous_subtype_val
  · let g (t : ℝ) : Module.End ℂ L := R.complexAdjointUnits (γ t : G)
    have hg (t : ℝ) : g t = P.ad (γ t) := R.complexAdjointUnits_coe_maximalCompact (γ t)
    have hg0 : g 0 = 1 := by rw [hg, hP.tangent_zero γ X hγ, map_one]
    refine hasDerivAt_exteriorPower_map q g _ hg0 (fun Y φ => ?_) w ℓ
    simp only [hg]
    exact hP.hasDerivAt_ad γ X hγ Y φ
  · have hk : R.complexAdjoint (k : G) X = P.ad k X :=
      LinearMap.congr_fun (R.complexAdjointUnits_coe_maximalCompact k) X
    simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply, hk] using R.exteriorAdjoint_lie q k X w

end Langlands.RealReductive.RealReductiveGroup
