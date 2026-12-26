import Langlands.Stabilization.Local.WeightedReal.IdentityComparison
import Langlands.Stabilization.Local.WeightedReal.InducedWeightedTraceProof
import Langlands.Stabilization.Local.WeightedReal.PairedNormalizationProof

/-! # Proof of the ordinary comparison and Haar scaling -/

noncomputable section

open MeasureTheory Langlands Langlands.Analysis Langlands.Archimedean
open Langlands.Endoscopy Langlands.RealReductive Langlands.GMFamily
open Langlands.TraceFormula.Ordinary.WeightedCharacter
open scoped Topology ContDiff Manifold NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v z r s

private def identityTwist {G : Type*} [Group G] [TopologicalSpace G] (π : HilbertRepresentation G) :
    TwistedAction (TwistedSpace.ofAut (MulEquiv.refl G)) 1 π where
  op := π.action
  invertible g := (Group.isUnit g).map π.action
  left g δ y := by
    change π.action (g * δ) y = _
    rw [map_mul]
    rfl
  right δ g y := by
    change π.action (δ * g) y = (1 : ℂ) • π.action δ (π.action g y)
    rw [map_mul, one_smul]
    rfl

private theorem weighted_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {F : Submodule ℂ V} (S : Submodule ℂ F) [FiniteDimensional ℂ S]
    (ℓ : V →L[ℂ] S) (M : S →L[ℂ] S) (B : V →L[ℂ] V) (c : ℂ) :
    weightedBlock (V := ↥S) M (actionOnType _ ℓ (c • B)) =
      c * weightedBlock (V := ↥S) M (actionOnType _ ℓ B) := by
  have he : (M.comp (actionOnType _ ℓ (c • B))).toLinearMap =
      c • (M.comp (actionOnType _ ℓ B)).toLinearMap := by
    ext y
    simp [actionOnType]
  rw [weightedBlock, weightedBlock, he, map_smul, smul_eq_mul]

private theorem scale_unique {T : Type*} [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
    {I : Type*} (D : Submodule ℂ T) (L : T →ₗ[ℂ] ℂ) (hL : Continuous L)
    (hu : ∀ L' : T →ₗ[ℂ] ℂ, Continuous L' → (∀ f : D, L' f.val = L f.val) → L' = L)
    (c : ℂ) (b : T → I → ℂ) (hs : ∀ f, HasSum (b f) (c * L f))
    (L' : T →ₗ[ℂ] ℂ) (hL' : Continuous L') (hs' : ∀ f : D, HasSum (b f.val) (L' f.val)) :
    L' = c • L := by
  have h : L' - c • L + L = L := by
    apply hu
    · exact (hL'.sub (continuous_const.mul hL)).add hL
    · intro f
      simp [smul_eq_mul, (hs' f).unique (hs f.val)]
  exact sub_eq_zero.mp ((add_left_inj L).mp (h.trans (zero_add L).symm))

open PairedNormalization in
private theorem compare_traces
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (R : RealReductiveGroup 𝔸 G)
    (π : HilbertRepresentation.{v,z} G) (h : HasRegularWeightedTraces.{u,v,v,z,r,s} 𝔸 G G R π) :
    HasIdentityComparison.{u,v,z,r,s} 𝔸 G R π := by
  let τ := identityTwist π
  refine ⟨τ, fun _ => rfl, ?_⟩
  intro μ _
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let : T2Space G := R.isEmbedding.t2Space
  let := R.secondCountableTopology
  let := testTopology R.lieAlgebra G
  intro K F ρ T U
  obtain ⟨ss, hp, ℓ, hℓ, ht⟩ := h _ _ τ 1 μ
  let := ss
  let I := KFiniteDual.Block ρ
  let p := fun i : I => KFiniteDual.proj i
  let := hp.fin
  refine ⟨ss, hp, ℓ, hℓ, ?_⟩
  intro E _ _ _ Φ a hΦ ha D hD r s x hx Y _ _ N hN han C hvec M Test ordinary
  let J := fun i => forward (H := ↥(p i).range) (K := Y i) a D r (N i) x
  let J' := fun i => backward (H := ↥(p i).range) (K := Y i) a D s (N i) x
  have hnorm (i : I) := pairedNormalization Φ a D hD r s (H := ↥(p i).range) (K := Y i)
    (N i) (hN i) x hx (han i)
  have he : (fun i => RegularWeight.chamber (H := ↥(p i).range) a (J i) (J' i)) = C :=
    funext fun i => (hnorm i).2.1
  obtain ⟨A, L, hA, hL, hact, htr, hfin, huniq⟩ := ht Φ a hΦ ha J J' (fun i => (hnorm i).1)
    (by rw [he]; exact hvec)
  refine ⟨A, L, hA, hL, ?_, fun f => ⟨(htr f).1, (htr f).2.1⟩, hfin, ?_⟩
  · intro f y i
    simpa only [U, ContinuousLinearMap.comp_apply, integratedManifoldTestAction_apply, one_smul]
      using hact f y i
  · intro c
    have hs (f : Test) : HasSum (ordinary c f) ((c : ℂ) * L f) := by
      let B := (integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra) π.action
        π.continuous_action μ f).comp (τ.op 1)
      have hb : U c f = (c : ℂ) • B := by
        ext y
        have hτ : τ.op 1 = 1 := map_one π.action
        simp only [U, B, hτ, smul_apply, ContinuousLinearMap.comp_apply,
          one_apply_eq_self, integratedManifoldTestAction_apply, integral_smul_nnreal_measure]
        exact (IsScalarTower.algebraMap_smul ℂ c _).symm
      apply (((htr f).2.2).mul_left (c : ℂ)).congr_fun
      intro i
      dsimp only [ordinary]
      rw [hb, (hnorm i).2.2]
      exact weighted_smul (V := π.Space) (F := F) (p i).range (ℓ i) _ B (c : ℂ)
    exact ⟨hs, scale_unique T L hL huniq (c : ℂ) (ordinary c) hs⟩

/-- Identity twist, comparison with the ordinary µ formula and scaling in the Haar measure. -/
theorem identityComparison
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] : IdentityComparisonStatement.{u,v,z,r,s} 𝔸 G := by
  intro R P σ ν hu hσ
  exact compare_traces 𝔸 G R (P.normalizedInduction σ ν)
    (inducedWeightedTrace 𝔸 G G R P σ ν hu hσ)

end Langlands.Stabilization.Local.WeightedReal
