import Langlands.Covering.KazhdanPatterson.KPArchCentralScalarStatement
import Langlands.Representation.Archimedean.SmoothIntertwiner

/-! # Infinitesimal Schur lemma with a commuting action -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace Langlands.KazhdanPatterson
open Langlands.Analysis Langlands.Archimedean Langlands.Geometry.Manifold MeasureTheory
open SmoothVectorManifold
open scoped Manifold ContDiff _root_.InnerProductSpace TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

local notation "I" => 𝓘(ℝ, E)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
local notation "U" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)

/-- A bounded operator in the commutant acts on the smooth vectors and
commutes there with the whole enveloping algebra. -/
private theorem commute_smooth (π : G →* (V →L[ℂ] V)) (L : V →L[ℂ] V)
    (hL : ∀ g v, L (π g v) = π g (L v)) (z : U) (v : smoothVectors I π) :
    L (envelopingAction I π z v) =
      (envelopingAction I π z (SmoothIntertwiner.map I π π L hL v) : V) := by
  induction z using InfinitesimalCharacter.envInduction generalizing v with
  | algebraMap c =>
    rw [AlgHom.commutes]
    exact map_smul L c (v : V)
  | «ι» Z =>
    revert v
    induction Z using TensorProduct.inductionOn with
    | tmul c X =>
      intro v
      rw [envelopingAction_ι_tmul, envelopingAction_ι_tmul, map_smul,
        SmoothIntertwiner.map_apply, SmoothIntertwiner.lieDerivative_map I π π L hL X v.property]
    | add X Y hX hY =>
      intro v
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hX, hY]
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hX, hY]
  | mul X Y hX hY =>
    simp only [map_mul, Module.End.mul_apply]
    rw [hX, show SmoothIntertwiner.map I π π L hL (envelopingAction I π Y v) =
      envelopingAction I π Y (SmoothIntertwiner.map I π π L hL v) from Subtype.ext (hY v)]

private theorem restriction_scalar (hG : IsHarishChandraClass (G := G) I)
    {A : Type} [Group A] (j : G →* A) (hj : ∀ x : A, ∃ a b, x = j a * b ∧ ∀ g, Commute b (j g))
    [CompleteSpace V] (ρ : A →* (V →L[ℂ] V))
    (hu : ∀ x v w, ⟪ρ x v, ρ x w⟫_ℂ = ⟪v,w⟫_ℂ) (hi : IsTopologicallyIrreducible ρ)
    (z : U) (hz : ∀ u, Commute z u) :
    ∃ c : ℂ, ∀ v : smoothVectors I (ρ.comp j),
      (envelopingAction I (ρ.comp j) z v : V) = c • (v : V) := by
  let π := ρ.comp j
  let W := smoothVectors I π
  by_cases hne : W = ⊥
  · refine ⟨0, fun v => ?_⟩
    have hv : (v : V) ∈ W := v.property
    rw [hne,Submodule.mem_bot] at hv
    have he : v = 0 := Subtype.ext hv
    rw [he, map_zero, Submodule.coe_zero, smul_zero]
  have hL (b : A) (hb : ∀ g, Commute b (j g)) (g : G) (v : V) :
      ρ b (π g v) = π g (ρ b v) := by
    change (ρ b * ρ (j g)) v = (ρ (j g) * ρ b) v
    rw [(hb g).map ρ |>.eq]
  have hW (x : A) (v : V) (hv : v ∈ W) : ρ x v ∈ W := by
    obtain ⟨a,b,rfl,hb⟩ := hj x
    rw [map_mul, mul_apply_eq_comp]
    exact isSmoothVector_apply I π (SmoothIntertwiner.isSmoothVector_map I π π (ρ b) (hL b hb) hv) a
  obtain ⟨z',hadj⟩ := exists_formalAdjoint I π (fun g => hu (j g)) z
  refine FormalAdjointCommutant.exists_eq_smul_of_formalAdjoint_commute ρ hu hi W hW hne
    (envelopingAction I π z) (envelopingAction I π z') hadj ?_
  intro x v
  obtain ⟨a,b,rfl,hb⟩ := hj x
  let w := SmoothIntertwiner.map I π π (ρ b) (hL b hb) v
  have h := apply_envelopingAction I π a (adjointEnveloping I a)
    (adjointEnveloping_ι_tmul I a) z w
  rw [adjointEnveloping_fixes_center I hG.2.2.1 a z hz] at h
  have he : (⟨ρ (j a * b) v,hW _ _ v.property⟩ : W) = smoothRepresentation I π a w := by
    apply Subtype.ext
    exact congrArg (fun L : V →L[ℂ] V => L v) (map_mul ρ (j a) b)
  rw [he, ← h, map_mul, mul_apply_eq_comp, commute_smooth π (ρ b) (hL b hb) z v]
  rfl

end

/-- A central element acts by the same scalar on every integrated
archimedean test for the given irreducible action. -/
theorem kpArchCentralScalar : KPArchCentralScalarStatement := by
  intro E _ _ _ G _ _ _ _ _ _ hG U A _ j hj V _ _ _ ρ hc hu hi z hz
  obtain ⟨c,hc'⟩ := restriction_scalar hG j hj ρ hu hi z hz
  refine ⟨c, ?_⟩
  intro _ _ μ _ L f
  apply ContinuousLinearMap.ext
  intro v
  have h := smoothIntegratedManifoldTestAction_enveloping_apply 𝓘(ℝ, E) (ρ.comp j) hc μ z f v
  exact (congrArg Subtype.val h).trans (hc' _)

end Langlands.KazhdanPatterson
