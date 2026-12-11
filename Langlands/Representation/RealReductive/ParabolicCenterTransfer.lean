import Langlands.Representation.RealReductive.ParabolicCentralAction

/-! # Transfer of the central action along a parabolic evaluation -/

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Algebra.LieCentralRadical
open Langlands.Archimedean
open UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private abbrev leviComplex := ℂ ⊗[ℝ] P.leviLieSubalgebra

private abbrev leviCenter :=
  Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (leviComplex P))

/-- A linear evaluation with the nilradical, zero Levi and split covariance
identifies the ambient central action with the specialized parabolic projection. -/
def ParabolicCenterTransferStatement : Prop :=
  ∀ (hz : ZeroLeviLieAlgebraStatement.{u, v}) (ν : P.ComplexDual)
    (p : R.envelopingCenter →ₐ[ℂ] leviCenter P),
    (∀ z : R.envelopingCenter,
      z.val - LieEnvelopingEquiv.map P.complexLeviInclusion (p z).val ∈
        generatorRightIdeal P.complexNilradical.toSubmodule) →
    ∀ {V : Type w} [AddCommGroup V] [Module ℂ V] {W : Type w'} [AddCommGroup W] [Module ℂ W]
      (dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
      (dW : P.zeroLevi.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)
      (L : V →ₗ[ℂ] W),
      (∀ X : R.lieAlgebra, (X : 𝔸) ∈ P.nilradical →
        ∀ y, L (dV ((1 : ℂ) ⊗ₜ[ℝ] X) y) = 0) →
      (∀ X : P.zeroLevi.lieAlgebra, ∀ y,
        L (dV ((1 : ℂ) ⊗ₜ[ℝ] P.zeroLeviLieMap hz X) y) = dW ((1 : ℂ) ⊗ₜ[ℝ] X) (L y)) →
      (∀ X : P.splitPart, ∀ y,
        L (dV ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap X) y) = (ν X + (P.rho X : ℂ)) • L y) →
      ∀ (χ : R.envelopingCenter →ₐ[ℂ] ℂ), HasSpecifiedInfinitesimalCharacter R dV χ →
        ∀ (z : R.envelopingCenter) (y : V),
          lift ℂ dW (P.leviCenterSpecialization hz ν (p z)).val (L y) = χ z • L y

set_option maxHeartbeats 800000 in
theorem parabolicCenterTransfer : ParabolicCenterTransferStatement.{u, v, w, w'} P := by
  intro hz ν p hp V _ _ W _ _ dV dW L hN hM hA χ hχ z y
  let U := lift ℂ dV
  have hnil (a : V) {X : R.complexLieAlgebra} (hX : X ∈ P.complexNilradical.toSubmodule) :
      L (dV X a) = 0 := by
    rw [P.complexNilradical_toSubmodule, Submodule.baseChange_eq_span] at hX
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨Y, hY, rfl⟩ := hX
      exact hN Y hY a
    | zero => simp
    | add X Y hX hY hx hy =>
      rw [map_add, LinearMap.add_apply, map_add, hx, hy, add_zero]
    | smul c X hX hx => rw [map_smul, LinearMap.smul_apply, map_smul, hx, smul_zero]
  have hright {b : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra}
      (hb : b ∈ generatorRightIdeal P.complexNilradical.toSubmodule) : L (U b y) = 0 := by
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨X, hX, c, rfl⟩ := hb
      rw [map_mul, Module.End.mul_apply]
      change L (lift ℂ dV (ι ℂ X) (U c y)) = 0
      rw [lift_ι_apply]
      exact hnil (U c y) hX
    | zero => rw [map_zero, LinearMap.zero_apply, map_zero]
    | add b c hb hc h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, add_zero]
    | smul c b hb h => rw [map_smul, LinearMap.smul_apply, map_smul, h, smul_zero]
  let VAct := U.comp (LieEnvelopingEquiv.map P.complexLeviInclusion)
  let WAct := (lift ℂ dW).comp (P.leviEvaluationProjection hz ν)
  let dVl := VAct.toLieHom.comp (ι ℂ)
  let dWl := WAct.toLieHom.comp (ι ℂ)
  have hVl (X : leviComplex P) : dVl X = dV (P.complexLeviInclusion X) := by
    change lift ℂ dV (LieEnvelopingEquiv.map P.complexLeviInclusion (ι ℂ X)) = _
    rw [LieEnvelopingEquiv.map_generator, lift_ι_apply]
  have hWl (X : leviComplex P) : dWl X =
      dW (baseChangeHom (K := ℂ) (P.leviZeroProjection hz) X) +
        algebraMap ℂ (Module.End ℂ W) (P.leviEvaluationShift ν X) := by
    change lift ℂ dW (P.leviEvaluationProjection hz ν (ι ℂ X)) = _
    rw [P.leviEvaluationProjection_ι, map_add, lift_ι_apply, AlgHom.commutes]
  have hL (X : leviComplex P) (a : V) : L (dVl X a) = dWl X (L a) := by
    induction X using TensorProduct.inductionOn with
    | add X Y hx hy =>
      rw [map_add, LinearMap.add_apply, map_add, hx, hy, map_add, LinearMap.add_apply]
    | tmul c X =>
      have hc : c • ((1 : ℂ) ⊗ₜ[ℝ] X) = c ⊗ₜ[ℝ] X := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [← hc]
      simp only [map_smul, LinearMap.smul_apply]
      congr 1
      rw [hVl, hWl]
      change L (dV (baseChangeHom (K := ℂ) P.leviInclusion
        (1 ⊗ₜ[ℝ] X)) a) = _
      have hinc : P.leviInclusion X = P.splitLieMap (P.leviSplitProjection X) +
          P.zeroLeviLieMap hz (P.leviZeroProjection hz X) := P.leviInclusion_eq_split_add_zero hz X
      rw [baseChangeHom_tmul, hinc,
        TensorProduct.tmul_add, map_add, LinearMap.add_apply, map_add, hA, hM,
        baseChangeHom_tmul, LinearMap.add_apply,
        Module.algebraMap_end_apply, P.leviEvaluationShift_tmul, one_smul, add_comm]
  have hU (b : UniversalEnvelopingAlgebra ℂ (leviComplex P)) : L (VAct b y) = WAct b (L y) := by
    have hv : lift ℂ dVl = VAct := by
      apply hom_ext
      apply LieHom.ext
      intro X
      change lift ℂ dVl (ι ℂ X) = dVl X
      exact lift_ι_apply ℂ dVl X
    have hw : lift ℂ dWl = WAct := by
      apply hom_ext
      apply LieHom.ext
      intro X
      change lift ℂ dWl (ι ℂ X) = dWl X
      exact lift_ι_apply ℂ dWl X
    have h := envelopingAction_intertwine dVl dWl L hL b y
    change L (lift ℂ dVl b y) = lift ℂ dWl b (L y) at h
    simpa only [hv, hw] using h
  have h := hright (hp z)
  rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at h
  change L (U z.val y) = L (VAct (p z).val y) at h
  change WAct (p z).val (L y) = _
  rw [← hU, ← h]
  change L (lift ℂ dV z.val y) = _
  rw [hχ z, Module.algebraMap_end_apply, map_smul]

end Langlands.RealReductive.ParabolicPair
