import Langlands.Representation.RealReductive.Vogan.RealParabolicCompactPair
import Langlands.Representation.RealReductive.ParabolicLeviEvaluation

/-!
# Coefficients for the real parabolic pair

Extend a zero Levi module by the character `ν + ρ` of the split
component and by trivial nilradical action. The resulting pair module
is the coefficient for evaluation on normalized parabolic induction.
-/

open scoped TensorProduct
open Langlands.Algebra (complexifiedLieSubalgebraEquiv)
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "hz" => Langlands.RealReductive.zeroLeviLieAlgebra
local notation "e" => complexifiedLieSubalgebraEquiv P.realParabolicLie

/-- Insertion of a split vector into the complexified parabolic. -/
def realParabolicSplitVector (H : P.splitPart) : P.complexParabolicLie :=
  e ((1 : ℂ) ⊗ₜ[ℝ] P.realParabolicLeviInclusion (P.splitLeviInclusion H))

/-- Insertion of a real nilradical vector into the complexified parabolic. -/
def realParabolicNilVector (X : R.lieAlgebra) (hX : (X : 𝔸) ∈ P.nilradical) :
    P.complexParabolicLie :=
  e ((1 : ℂ) ⊗ₜ[ℝ] (⟨X, P.nilradical_le_parabolicSubalgebra hX⟩ : P.realParabolicLie))

@[simp]
theorem coe_realParabolicSplitVector (H : P.splitPart) :
    (P.realParabolicSplitVector H : R.complexLieAlgebra) = (1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H :=
  rfl

@[simp]
theorem coe_realParabolicNilVector (X : R.lieAlgebra) (hX : (X : 𝔸) ∈ P.nilradical) :
    (P.realParabolicNilVector X hX : R.complexLieAlgebra) = (1 : ℂ) ⊗ₜ[ℝ] X :=
  rfl

private theorem exists_realParabolic_decomposition (X : P.realParabolicLie) :
    ∃ (H : P.splitPart) (M : P.zeroLevi.lieAlgebra) (N : R.lieAlgebra)
      (hN : (N : 𝔸) ∈ P.nilradical),
      X = P.realParabolicZeroLeviInclusion M +
        P.realParabolicLeviInclusion (P.splitLeviInclusion H) +
        (⟨N, P.nilradical_le_parabolicSubalgebra hN⟩ : P.realParabolicLie) := by
  have hX : ((X.val : R.lieAlgebra) : 𝔸) ∈ P.leviLie ⊔ P.nilradical :=
    P.parabolicSubalgebra_eq ▸ X.prop
  obtain ⟨L, hL, N, hN, hSum⟩ := Submodule.mem_sup.mp hX
  let l : P.leviLieSubalgebra := ⟨L, hL⟩
  let n : R.lieAlgebra := ⟨N, P.parabolicSubalgebra_le_ambientLieAlgebra
    (P.nilradical_le_parabolicSubalgebra hN)⟩
  refine ⟨P.leviSplitProjection l, P.leviZeroProjection hz l, n, hN, ?_⟩
  apply Subtype.ext
  change X.val = P.zeroLeviLieMap hz (P.leviZeroProjection hz l) +
    P.splitLieMap (P.leviSplitProjection l) + n
  have hL' : P.leviInclusion l = P.splitLieMap (P.leviSplitProjection l) +
      P.zeroLeviLieMap hz (P.leviZeroProjection hz l) :=
    P.leviInclusion_eq_split_add_zero hz l
  rw [add_comm (P.zeroLeviLieMap hz _), ← hL']
  exact Subtype.ext hSum.symm

/-- Zero Levi, split, and nilradical real directions span the complexified
parabolic over `ℂ`. -/
theorem complexParabolicLie_le_of_directions (S : Submodule ℂ P.complexParabolicLie)
    (hM : ∀ X : P.zeroLevi.lieAlgebra, P.complexParabolicZeroLeviInclusion (1 ⊗ₜ[ℝ] X) ∈ S)
    (hA : ∀ H : P.splitPart, P.realParabolicSplitVector H ∈ S)
    (hN : ∀ (X : R.lieAlgebra) (hX : (X : 𝔸) ∈ P.nilradical), P.realParabolicNilVector X hX ∈ S)
    (X : P.complexParabolicLie) : X ∈ S := by
  obtain ⟨Y, rfl⟩ := (complexifiedLieSubalgebraEquiv P.realParabolicLie).surjective X
  induction Y using TensorProduct.inductionOn with
  | tmul z Y =>
    change e (z ⊗ₜ[ℝ] Y) ∈ S
    have h : e (z ⊗ₜ[ℝ] Y) = z • e ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h]
    apply S.smul_mem
    obtain ⟨H, M, N, hN', rfl⟩ := P.exists_realParabolic_decomposition Y
    rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add]
    exact S.add_mem (S.add_mem (hM M) (hA H)) (hN N hN')
  | add X Y hX hY =>
    change e (X + Y) ∈ S
    rw [map_add]
    exact S.add_mem hX hY

theorem realParabolicAdjoint_split (k : P.zeroLevi.maximalCompact) (H : P.splitPart) :
    P.realParabolicAdjoint k (P.realParabolicSplitVector H) = P.realParabolicSplitVector H := by
  apply Subtype.ext
  change R.pairAdjoint (P.zeroLeviCompactMap k) (P.realParabolicSplitVector H).val =
    (P.realParabolicSplitVector H).val
  rw [coe_realParabolicSplitVector, R.pairAdjoint_tmul]
  congr 1
  apply Subtype.ext
  rw [R.coe_maximalCompactAdjoint, ← R.ad_apply]
  exact (P.mem_leviSubgroup.mp k.val.prop.1) H H.prop

theorem realParabolicAdjoint_nil (k : P.zeroLevi.maximalCompact)
    (X : R.lieAlgebra) (hX : (X : 𝔸) ∈ P.nilradical) :
    ∃ (Y : R.lieAlgebra) (hY : (Y : 𝔸) ∈ P.nilradical),
      P.realParabolicAdjoint k (P.realParabolicNilVector X hX) = P.realParabolicNilVector Y hY := by
  let Y := R.maximalCompactAdjoint (P.zeroLeviCompactMap k) X
  have hY : (Y : 𝔸) ∈ P.nilradical := by
    dsimp only [Y]
    rw [R.coe_maximalCompactAdjoint, ← R.ad_apply]
    exact P.ad_mem_nilradical_of_mem_compact_parabolic (P.zeroLeviCompactMap k).prop
      (P.zeroLeviCompactMap_mem_parabolic k) hX
  refine ⟨Y, hY, Subtype.ext ?_⟩
  change R.pairAdjoint (P.zeroLeviCompactMap k) (P.realParabolicNilVector X hX).val =
    (P.realParabolicNilVector Y hY).val
  rw [coe_realParabolicNilVector, coe_realParabolicNilVector, R.pairAdjoint_tmul]

variable (W : ModuleRep.{v, u, w} P.zeroLevi.harishChandraPair) (ν : P.ComplexDual)

/-- The Lie action with split shift `ν + ρ` and trivial nilradical. -/
def realParabolicCoefficientLie : P.complexParabolicLie →ₗ⁅ℂ⁆ Module.End ℂ W.Space :=
  let ρ := (UniversalEnvelopingAlgebra.lift ℂ W.lieAction).comp (P.leviEvaluationProjection hz ν)
  (ρ.toLieHom.comp (UniversalEnvelopingAlgebra.ι ℂ)).comp P.complexParabolicLeviProjection

private theorem realParabolicCoefficientLie_tmul (L : P.leviLieSubalgebra) (x : W.Space) :
    P.realParabolicCoefficientLie W ν (e (1 ⊗ₜ[ℝ] P.realParabolicLeviInclusion L)) x =
      W.lieAction (1 ⊗ₜ[ℝ] P.leviZeroProjection hz L) x +
        (ν (P.leviSplitProjection L) + (P.rho (P.leviSplitProjection L) : ℂ)) • x := by
  change UniversalEnvelopingAlgebra.lift ℂ W.lieAction
      (P.leviEvaluationProjection hz ν (UniversalEnvelopingAlgebra.ι ℂ
        (P.complexParabolicLeviProjection (e (1 ⊗ₜ[ℝ] P.realParabolicLeviInclusion L))))) x = _
  rw [P.complexParabolicLeviProjection_tmul, P.realParabolicLeviProjection_inclusion,
    P.leviEvaluationProjection_ι, Langlands.Algebra.LieCentralRadical.baseChangeHom_tmul, map_add,
    UniversalEnvelopingAlgebra.lift_ι_apply, AlgHom.commutes]
  simp only [LinearMap.add_apply, Module.algebraMap_end_apply, P.leviEvaluationShift_tmul, one_smul]

theorem realParabolicCoefficientLie_zeroLevi (X : P.zeroLevi.lieAlgebra) (x : W.Space) :
    P.realParabolicCoefficientLie W ν (P.complexParabolicZeroLeviInclusion (1 ⊗ₜ[ℝ] X)) x =
      W.lieAction (1 ⊗ₜ[ℝ] X) x := by
  change P.realParabolicCoefficientLie W ν (e (1 ⊗ₜ[ℝ]
    P.realParabolicLeviInclusion (P.zeroLeviToLevi hz X))) x = _
  rw [P.realParabolicCoefficientLie_tmul, P.leviZeroProjection_zeroLevi,
    P.leviSplitProjection_zeroLevi, map_zero, map_zero, Complex.ofReal_zero, add_zero, zero_smul,
    add_zero]

theorem realParabolicCoefficientLie_split (H : P.splitPart) (x : W.Space) :
    P.realParabolicCoefficientLie W ν (P.realParabolicSplitVector H) x =
      (ν H + (P.rho H : ℂ)) • x := by
  have hA : P.leviSplitProjection (P.splitLeviInclusion H) = H :=
    Subtype.ext (P.splitProj_of_mem H.prop)
  have hM : P.leviZeroProjection hz (P.splitLeviInclusion H) = 0 := by
    apply Subtype.ext
    change (H : 𝔸) - P.splitProj H = 0
    rw [P.splitProj_of_mem H.prop, sub_self]
  rw [realParabolicSplitVector, P.realParabolicCoefficientLie_tmul, hA, hM, TensorProduct.tmul_zero,
    map_zero, LinearMap.zero_apply, zero_add]

theorem realParabolicCoefficientLie_nil (X : R.lieAlgebra) (hX : (X : 𝔸) ∈ P.nilradical)
    (x : W.Space) :
    P.realParabolicCoefficientLie W ν (P.realParabolicNilVector X hX) x = 0 := by
  have h : P.complexParabolicLeviProjection (P.realParabolicNilVector X hX) = 0 := by
    rw [realParabolicNilVector, P.complexParabolicLeviProjection_tmul,
      P.realParabolicLeviProjection_nil hX, TensorProduct.tmul_zero]
  unfold realParabolicCoefficientLie
  simp only [LieHom.comp_apply, h, map_zero, LinearMap.zero_apply]

private theorem coefficient_covariant (k : P.zeroLevi.maximalCompact) (X : P.complexParabolicLie)
    (x : W.Space) :
    W.groupAction k (P.realParabolicCoefficientLie W ν X x) =
      P.realParabolicCoefficientLie W ν (P.realParabolicAdjoint k X) (W.groupAction k x) := by
  let d := (P.realParabolicCoefficientLie W ν).toLinearMap
  let A := (W.groupAction k).comp ((LinearMap.applyₗ (R := ℂ) x).comp d)
  let B := ((LinearMap.applyₗ (R := ℂ) (W.groupAction k x)).comp d).comp (P.realParabolicAdjoint k)
  suffices h : X ∈ LinearMap.ker (A - B) from sub_eq_zero.mp (LinearMap.mem_ker.mp h)
  refine P.complexParabolicLie_le_of_directions (LinearMap.ker (A - B)) ?_ ?_ ?_ X
  · intro Y
    apply LinearMap.mem_ker.mpr
    apply sub_eq_zero.mpr
    change W.groupAction k
      (P.realParabolicCoefficientLie W ν (P.complexParabolicZeroLeviInclusion (1 ⊗ₜ[ℝ] Y)) x) =
      P.realParabolicCoefficientLie W ν
        (P.realParabolicAdjoint k (P.complexParabolicZeroLeviInclusion (1 ⊗ₜ[ℝ] Y)))
        (W.groupAction k x)
    rw [P.realParabolicAdjoint_zeroLeviInclusion, P.zeroLevi.pairAdjoint_tmul,
      P.realParabolicCoefficientLie_zeroLevi, P.realParabolicCoefficientLie_zeroLevi]
    exact W.isGKModule.2.2.2 k _ x
  · intro H
    apply LinearMap.mem_ker.mpr
    apply sub_eq_zero.mpr
    change W.groupAction k (P.realParabolicCoefficientLie W ν (P.realParabolicSplitVector H) x) =
      P.realParabolicCoefficientLie W ν (P.realParabolicAdjoint k (P.realParabolicSplitVector H))
        (W.groupAction k x)
    rw [P.realParabolicAdjoint_split, P.realParabolicCoefficientLie_split,
      P.realParabolicCoefficientLie_split, map_smul]
  · intro Y hY
    obtain ⟨Z, hZ, hAd⟩ := P.realParabolicAdjoint_nil k Y hY
    apply LinearMap.mem_ker.mpr
    apply sub_eq_zero.mpr
    change W.groupAction k (P.realParabolicCoefficientLie W ν (P.realParabolicNilVector Y hY) x) =
      P.realParabolicCoefficientLie W ν (P.realParabolicAdjoint k (P.realParabolicNilVector Y hY))
        (W.groupAction k x)
    rw [hAd, P.realParabolicCoefficientLie_nil, P.realParabolicCoefficientLie_nil, map_zero]

/-- The parabolic coefficient module for normalized induction. -/
abbrev realParabolicCoefficient : ModuleRep.{v, u, w} P.realParabolicPair where
  Space := W.Space
  groupAction := W.groupAction
  lieAction := P.realParabolicCoefficientLie W ν
  isGKModule := by
    refine ⟨W.isGKModule.1, W.isGKModule.2.1, ?_, P.coefficient_covariant W ν⟩
    rintro γ _ ⟨Z, hZ, rfl⟩ x l
    obtain ⟨hOne, Y, rfl, hY⟩ := hZ
    rw [P.realParabolicCoefficientLie_zeroLevi]
    exact W.isGKModule.2.2.1 γ _ ⟨hOne, Y, rfl, hY⟩ x l

/-- The action of the three kinds of parabolic directions on the
coefficient for normalized induction. -/
def RealParabolicCoefficientStatement : Prop :=
  (∀ (X : P.zeroLevi.lieAlgebra) (x : W.Space),
    (P.realParabolicCoefficient W ν).lieAction (P.complexParabolicZeroLeviInclusion (1 ⊗ₜ[ℝ] X)) x =
      W.lieAction (1 ⊗ₜ[ℝ] X) x) ∧
  (∀ (H : P.splitPart) (x : W.Space),
    (P.realParabolicCoefficient W ν).lieAction (P.realParabolicSplitVector H) x =
      (ν H + (P.rho H : ℂ)) • x) ∧
  ∀ (X : R.lieAlgebra) (hX : (X : 𝔸) ∈ P.nilradical) (x : W.Space),
    (P.realParabolicCoefficient W ν).lieAction (P.realParabolicNilVector X hX) x = 0

theorem realParabolicCoefficientStatement : P.RealParabolicCoefficientStatement W ν :=
  ⟨P.realParabolicCoefficientLie_zeroLevi W ν, P.realParabolicCoefficientLie_split W ν,
    P.realParabolicCoefficientLie_nil W ν⟩

#check RealParabolicCoefficientStatement

end Langlands.RealReductive.ParabolicPair
