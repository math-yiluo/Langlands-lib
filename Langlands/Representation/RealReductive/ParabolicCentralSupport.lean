import Langlands.Representation.RealReductive.ParabolicCenterTransfer
import Langlands.Representation.RealReductive.GeneralizedCentralCharacterDecomposition

/-! # Generalized central support under parabolic evaluation -/

noncomputable section
set_option autoImplicit false
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Algebra.LieCentralRadical
open Langlands.Archimedean
open UniversalEnvelopingAlgebra
open scoped TensorProduct
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
open private centerAction commute_centerAction mem_centerOrbit centerOrbit_eq_iSup_inf from
  Langlands.Representation.RealReductive.GeneralizedCentralCharacterDecomposition

section Support
open Module.End
variable {L W ι : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup W] [Module ℂ W]
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)

/-- Sum of the generalized central blocks whose algebra characters take the
specified values on a family of central elements. -/
def centralSupportOver (d : L →ₗ⁅ℂ⁆ Module.End ℂ W) (p : ι → Z) (χ : ι → ℂ) : Submodule ℂ W :=
  ⨆ (γ : Z →ₐ[ℂ] ℂ) (_ : ∀ i, γ (p i) = χ i), generalizedEigenspace d γ

/-- Under local finiteness, individual generalized eigenvalue constraints
force membership in the sum of the matching joint blocks. -/
theorem mem_centralSupportOver (d : L →ₗ⁅ℂ⁆ Module.End ℂ W) (p : ι → Z) (χ : ι → ℂ)
    (hfin : ∀ w, FiniteDimensional ℂ (envelopingCenterOrbitSpan d w)) (w : W)
    (hw : ∀ i, w ∈ (lift ℂ d (p i).val).maxGenEigenspace (χ i)) :
    w ∈ centralSupportOver d p χ := by
  have hle : envelopingCenterOrbitSpan d w ≤ centralSupportOver d p χ := by
    rw [← centerOrbit_eq_iSup_inf d w (hfin w)]
    refine iSup_le fun ψ => ?_
    by_cases h : envelopingCenterOrbitSpan d w ⊓ generalizedEigenspace d ψ = ⊥
    · rw [h]; exact bot_le
    have hψ : generalizedEigenspace d ψ ≠ ⊥ := by
      intro he
      exact h (by rw [he, inf_bot_eq])
    obtain ⟨γ, hγ⟩ := exists_algHom_of_generalizedEigenspace_ne_bot d hψ hfin
    have hm (i : ι) : γ (p i) = χ i := by
      rw [hγ]
      by_contra hn
      have hs : envelopingCenterOrbitSpan d w ≤ (centerAction d (p i)).maxGenEigenspace (χ i) :=
        Submodule.span_le.mpr (by
          rintro _ ⟨z, rfl⟩
          exact mapsTo_maxGenEigenspace_of_comm (commute_centerAction d (p i) z) _ (hw i))
      exact h (((centerAction d (p i)).disjoint_genEigenspace (Ne.symm hn) ⊤ ⊤).mono hs
        (show generalizedEigenspace d ψ ≤ _ from iInf_le _ (p i))).eq_bot
    have he : (γ : Z → ℂ) = ψ := funext hγ
    apply inf_le_right.trans
    rw [← he]
    exact le_iSup_of_le γ (le_iSup (fun _ : ∀ i, γ (p i) = χ i => generalizedEigenspace d γ) hm)
  exact hle (mem_centerOrbit d w)

end Support

namespace ParabolicPair
universe u v w w'
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
private abbrev leviComplex := ℂ ⊗[ℝ] P.leviLieSubalgebra
private abbrev leviCenter := Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (leviComplex P))

variable (hz : ZeroLeviLieAlgebraStatement.{u,v}) (ν : P.ComplexDual)
    (p : R.envelopingCenter →ₐ[ℂ] leviCenter P)
    (hp : ∀ z : R.envelopingCenter,
      z.val - LieEnvelopingEquiv.map P.complexLeviInclusion (p z).val ∈
        generatorRightIdeal P.complexNilradical.toSubmodule)
    {V : Type w} [AddCommGroup V] [Module ℂ V] {W : Type w'} [AddCommGroup W] [Module ℂ W]
    (dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (dW : P.zeroLevi.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)
    (L : V →ₗ[ℂ] W)
    (hN : ∀ X : R.lieAlgebra, (X : 𝔸) ∈ P.nilradical →
      ∀ y, L (dV ((1 : ℂ) ⊗ₜ[ℝ] X) y) = 0)
    (hM : ∀ X : P.zeroLevi.lieAlgebra, ∀ y,
      L (dV ((1 : ℂ) ⊗ₜ[ℝ] P.zeroLeviLieMap hz X) y) = dW ((1 : ℂ) ⊗ₜ[ℝ] X) (L y))
    (hA : ∀ X : P.splitPart, ∀ y,
      L (dV ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap X) y) = (ν X + (P.rho X : ℂ)) • L y)
include hp hN hM hA

set_option maxHeartbeats 800000 in
/-- Intertwining identity underlying `parabolicCenterTransfer`, before any
hypothesis on the central action on the source. -/
theorem parabolicEvaluation_intertwines_center (z : R.envelopingCenter) (y : V) :
    L (lift ℂ dV z.val y) = lift ℂ dW (P.leviCenterSpecialization hz ν (p z)).val (L y) := by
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
  exact h.trans (hU (p z).val)

/-- Evaluation of a generalized central vector belongs to the sum of the
generalized blocks for compatible Levi characters. -/
theorem parabolicEvaluation_mem_centralSupportOver
    (hfin : ∀ w, FiniteDimensional ℂ (envelopingCenterOrbitSpan dW w))
    {χ : R.envelopingCenter → ℂ} {y : V} (hy : y ∈ generalizedEigenspace dV χ) :
    L y ∈ centralSupportOver dW (fun z => P.leviCenterSpecialization hz ν (p z)) χ := by
  refine mem_centralSupportOver _ _ _ hfin _ fun z => ?_
  rw [Module.End.mem_maxGenEigenspace]
  let T := lift ℂ dV z.val - χ z • 1
  let S := lift ℂ dW (P.leviCenterSpecialization hz ν (p z)).val - χ z • 1
  have h (x : V) : L (T x) = S (L x) := by
    simp only [T, S, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_smul, P.parabolicEvaluation_intertwines_center hz ν p hp dV dW L hN hM hA]
  have hpow (n : ℕ) : L ((T ^ n) y) = (S ^ n) (L y) := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', Module.End.mul_apply, h, ih]
  obtain ⟨n, hn⟩ := mem_generalizedEigenspace.mp hy z
  refine ⟨n, ?_⟩
  exact (hpow n).symm.trans ((congrArg L hn).trans (map_zero L))

end ParabolicPair
end Langlands.RealReductive
