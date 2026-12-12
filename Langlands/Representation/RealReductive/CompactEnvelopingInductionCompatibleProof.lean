import Langlands.Representation.RealReductive.CompactEnvelopingInductionCompatibleStatement
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.PairCompatibleProof
import Langlands.Representation.Archimedean.EnvelopingInduction
import Langlands.Representation.CompactFiniteTensorRepresentation
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Compatibility of the actions on compact enveloping induction -/

open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Algebra Langlands.Archimedean.HarishChandraPair
open Langlands.Archimedean.InfinitesimalCharacter UniversalEnvelopingAlgebra
open FiniteVectors CompactEnvelopingInduction
open Langlands.Representation (HasContinuousFiniteOrbits exists_orbit_expansion)

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

private theorem hasDerivAt_bilinear_orbit {K V W : Type*} [Group K]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    {γ : ℝ → K} (hγ₀ : γ 0 = 1) {x dx : V} {y dy : W}
    (hx : IsFiniteVector ρ x)
    (hdx : ∀ l : V →ₗ[ℂ] ℂ, HasDerivAt (fun t => l (ρ (γ t) x)) (l dx) 0)
    (hdy : ∀ l : W →ₗ[ℂ] ℂ, HasDerivAt (fun t => l (σ (γ t) y)) (l dy) 0)
    (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => B (ρ (γ t) x) (σ (γ t) y)) (B dx y + B x dy) 0 := by
  obtain ⟨n, e, c, he⟩ := exists_orbit_expansion x hx
  have hB (k : K) (z : W) : B (ρ k x) z = ∑ i, c i (ρ k x) * B (e i) z := by
    conv_lhs => rw [he k]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hs : HasDerivAt (fun t : ℝ => ∑ i, c i (ρ (γ t) x) * B (e i) (σ (γ t) y))
      (∑ i, (c i dx * B (e i) y + c i (ρ 1 x) * B (e i) dy)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    simpa only [hγ₀, map_one, Module.End.one_apply] using (hdx (c i)).fun_mul (hdy (B (e i)))
  have hsx : HasDerivAt (fun t : ℝ => ∑ i, c i (ρ (γ t) x) * B (e i) y)
      (∑ i, c i dx * B (e i) y) 0 :=
    HasDerivAt.fun_sum fun i _ => (hdx (c i)).mul_const (B (e i) y)
  have heq : (∑ i, c i dx * B (e i) y) = B dx y :=
    (hsx.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hB (γ t) y)).unique
      (hdx (B.flip y))
  rw [Finset.sum_add_distrib, heq, ← hB 1 dy, map_one, Module.End.one_apply] at hs
  exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hB (γ t) (σ (γ t) y))

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "ρ" => adjointRepresentation R

private theorem adjointOrbitProperties (a : U) :
    IsFiniteVector ρ a ∧
      (∀ ℓ : U →ₗ[ℂ] ℂ, Continuous fun k => ℓ (ρ k a)) ∧
      ∀ (γ : ℝ → R.maximalCompact) (X : R.complexLieAlgebra),
        R.harishChandraPair.IsTangent γ X → ∀ ℓ : U →ₗ[ℂ] ℂ,
        HasDerivAt (fun t => ℓ (ρ (γ t) a)) (ℓ (ι ℂ X * a - a * ι ℂ X)) 0 := by
  induction a using envInduction with
  | algebraMap c =>
    have hfixed (k : R.maximalCompact) : ρ k (algebraMap ℂ U c) = algebraMap ℂ U c :=
      (R.envelopingAdjoint (k : G)).commutes c
    refine ⟨?_, ?_, ?_⟩
    · apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {algebraMap ℂ U c})
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change ρ k (algebraMap ℂ U c) ∈ _
      rw [hfixed]
      exact Submodule.subset_span (Set.mem_singleton _)
    · intro ℓ
      simpa only [hfixed] using (continuous_const (y := ℓ (algebraMap ℂ U c)))
    · intro γ X _ ℓ
      have hzero : ι ℂ X * algebraMap ℂ U c - algebraMap ℂ U c * ι ℂ X = 0 :=
        sub_eq_zero.mpr (Algebra.commutes c (ι ℂ X)).symm
      simpa only [hfixed, hzero, map_zero] using
        hasDerivAt_const (0 : ℝ) (ℓ (algebraMap ℂ U c))
  | ι Y =>
    have hgen (k : R.maximalCompact) : ρ k (ι ℂ Y) = ι ℂ (R.pairAdjoint k Y) := by
      change R.envelopingAdjoint (k : G) (ι ℂ Y) = _
      rw [R.envelopingAdjoint_ι, ← pairAdjoint_eq_complexAdjoint]
    refine ⟨?_, ?_, ?_⟩
    · apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (ι ℂ).toLinearMap)
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change ρ k (ι ℂ Y) ∈ _
      rw [hgen]
      exact ⟨R.pairAdjoint k Y, rfl⟩
    · intro ℓ
      simp only [hgen, pairAdjoint_eq_complexAdjoint]
      exact
        (R.continuous_apply_complexAdjoint (ℓ.comp (ι ℂ).toLinearMap) Y).comp continuous_subtype_val
    · intro γ X hγ ℓ
      have hd := R.harishChandraPair_isCompatible.hasDerivAt_ad γ X hγ Y
        (ℓ.comp (ι ℂ).toLinearMap)
      change HasDerivAt (fun t => ℓ (ι ℂ (R.pairAdjoint (γ t) Y))) (ℓ (ι ℂ ⁅X, Y⁆)) 0 at hd
      simpa only [hgen, LieHom.map_lie, LieRing.of_associative_ring_bracket] using hd
  | add a b ha hb =>
    refine ⟨ha.1.add hb.1, ?_, ?_⟩
    · intro ℓ
      simpa only [map_add] using (ha.2.1 ℓ).fun_add (hb.2.1 ℓ)
    · intro γ X hγ ℓ
      simpa only [map_add, mul_add, add_mul, add_sub_add_comm] using
        (ha.2.2 γ X hγ ℓ).fun_add (hb.2.2 γ X hγ ℓ)
  | mul a b ha hb =>
    have hmul (k : R.maximalCompact) : ρ k (a * b) = ρ k a * ρ k b :=
      map_mul (R.envelopingAdjoint (k : G)) a b
    let M : U →ₗ[ℂ] U →ₗ[ℂ] U := (Algebra.lmul ℂ U).toLinearMap
    refine ⟨?_, ?_, ?_⟩
    · let A := orbitSpan ρ a
      let B := orbitSpan ρ b
      have hA : A.FG := Module.Finite.iff_fg.mp ha.1
      have hB : B.FG := Module.Finite.iff_fg.mp hb.1
      let : FiniteDimensional ℂ (Submodule.map₂ M A B) :=
        Module.Finite.iff_fg.mpr (hA.map₂ M hB)
      apply Submodule.finiteDimensional_of_le (S₂ := Submodule.map₂ M A B)
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change ρ k (a * b) ∈ _
      rw [hmul]
      exact Submodule.apply_mem_map₂ M (action_mem_orbitSpan ρ k a) (action_mem_orbitSpan ρ k b)
    · intro ℓ
      obtain ⟨n, e, c, he⟩ := exists_orbit_expansion a ha.1
      have hsum (k : R.maximalCompact) :
          ℓ (ρ k (a * b)) = ∑ i, c i (ρ k a) * ℓ (e i * ρ k b) := by
        conv_lhs => rw [hmul, he k]
        rw [Finset.sum_mul, map_sum]
        simp only [smul_mul_assoc, map_smul, smul_eq_mul]
      simp_rw [hsum]
      exact continuous_finsetSum _ fun i _ =>
        (ha.2.1 (c i)).mul (hb.2.1 (ℓ.comp (LinearMap.mulLeft ℂ (e i))))
    · intro γ X hγ ℓ
      have hd := hasDerivAt_bilinear_orbit ρ ρ
        (R.harishChandraPair_isCompatible.tangent_zero γ X hγ)
        ha.1 (ha.2.2 γ X hγ) (hb.2.2 γ X hγ) (M.compr₂ ℓ)
      change HasDerivAt (fun t => ℓ (ρ (γ t) a * ρ (γ t) b))
        (ℓ ((ι ℂ X * a - a * ι ℂ X) * b) + ℓ (a * (ι ℂ X * b - b * ι ℂ X))) 0 at hd
      have hcomm : (ι ℂ X * a - a * ι ℂ X) * b + a * (ι ℂ X * b - b * ι ℂ X) =
          ι ℂ X * (a * b) - (a * b) * ι ℂ X := by noncomm_ring
      rw [← map_add, hcomm] at hd
      simpa only [hmul] using hd

/-- In the balanced quotient the diagonal derivative is the left compact Lie action. -/
theorem compactEnvelopingInductionCompatible :
    CompactEnvelopingInductionCompatibleStatement.{u, v, w} R := by
  intro E
  let S := InducedAlgebraModule.relations (compactInclusion R) (coefficientAction E)
  let τ := (ρ).tprod E.groupAction
  have hτ : HasContinuousFiniteOrbits τ :=
    HasContinuousFiniteOrbits.tprod
      ⟨fun a => (adjointOrbitProperties R a).1, fun a => (adjointOrbitProperties R a).2.1⟩
      ⟨E.isGKModule.1, E.isGKModule.2.1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨z, rfl⟩ := S.mkQ_surjective q
    let : Module.Finite ℂ (orbitSpan τ z) := hτ.1 z
    apply Submodule.finiteDimensional_of_le (S₂ := (orbitSpan τ z).map S.mkQ)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨τ k z, action_mem_orbitSpan τ k z, rfl⟩
  · intro q ℓ
    obtain ⟨z, rfl⟩ := S.mkQ_surjective q
    exact hτ.2 z (ℓ.comp S.mkQ)
  · intro γ X hγ q ℓ
    obtain ⟨z, rfl⟩ := S.mkQ_surjective q
    induction z using TensorProduct.inductionOn with
    | tmul a e =>
      let Z : R.kAlgebra := ⟨X, R.harishChandraPair_isCompatible.tangent_mem_kAlgebra γ X hγ⟩
      have hZ : R.compactPair.IsTangent γ Z := hγ
      have hA := adjointOrbitProperties R a
      have hd := hasDerivAt_bilinear_orbit ρ E.groupAction
        (R.harishChandraPair_isCompatible.tangent_zero γ X hγ) hA.1
        (hA.2.2 γ X hγ) (E.isGKModule.2.2.1 γ Z hZ e)
        (TensorProduct.curry (ℓ.comp S.mkQ))
      change HasDerivAt (fun t => ℓ (tensor E (R.envelopingAdjoint (γ t : G) a)
        (E.groupAction (γ t) e)))
        (ℓ (tensor E (ι ℂ X * a - a * ι ℂ X) e) + ℓ (tensor E a (E.lieAction Z e))) 0 at hd
      have hsub :
          tensor E (ι ℂ X * a - a * ι ℂ X) e =
            tensor E (ι ℂ X * a) e - tensor E (a * ι ℂ X) e :=
        (S.mkQ.comp ((TensorProduct.mk ℂ U E.Space).flip e)).map_sub _ _
      rw [hsub, map_sub, show tensor E (a * ι ℂ X) e = tensor E a (E.lieAction Z e) from
        balance E a Z e, sub_add_cancel] at hd
      change HasDerivAt (fun t => ℓ (groupAction E (γ t) (tensor E a e)))
        (ℓ (lieAction E X (tensor E a e))) 0
      simpa only [groupAction_tensor, lieAction_tensor] using hd
    | add z z' hz hz' =>
      simpa only [map_add] using hz.fun_add hz'
  · intro k X q
    obtain ⟨z, rfl⟩ := S.mkQ_surjective q
    induction z using TensorProduct.inductionOn with
    | tmul a e =>
      change groupAction E k (lieAction E X (tensor E a e)) =
        lieAction E (R.pairAdjoint k X) (groupAction E k (tensor E a e))
      rw [lieAction_tensor, groupAction_tensor, groupAction_tensor, lieAction_tensor,
        map_mul, R.envelopingAdjoint_ι, ← pairAdjoint_eq_complexAdjoint]
    | add z z' hz hz' =>
      simp only [map_add, hz, hz']

/-- The Harish-Chandra module induced from the compact pair. -/
def CompactEnvelopingInduction.inducedModule (E : ModuleRep.{v, u, w} R.compactPair) :
    GKModule.{u, v, max u w} R where
  Space := Space E
  compactAction := groupAction E
  lieAction := lieAction E
  compatible := compactEnvelopingInductionCompatible R E

end Langlands.RealReductive
