import Langlands.Representation.Archimedean.CoverJacquetFrobeniusEmbedding

/-! # Scalar action of the center for finite central covers -/

set_option maxHeartbeats 850000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R}

local notation "K" => R.coverMaximalCompact p
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "s" => R.coverCompactFiniteKAction p hp π
local notation "D" => R.coverCompactFiniteLieAction p hp π
local notation "A" => R.coverCompactFiniteEnvelopingAction p hp π
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "𝓘R" => 𝓘(ℝ, R.lieAlgebra)

/-- The restriction of the enveloping action to the center. -/
def coverCompactFiniteCenterAction (R : RealReductiveGroup 𝔸 G) (p : E →* G)
    (hp : IsFiniteCentralCover p)
    (π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)) :
    R.envelopingCenter →ₐ[ℂ] Module.End ℂ (R.coverCompactFinitePart p hp π) :=
  (R.coverCompactFiniteEnvelopingAction p hp π).comp R.envelopingCenter.val

private theorem compact_commute_center (hR : R.IsInnerType) (k : K)
    {z : 𝔘} (hz : z ∈ R.envelopingCenter) (w : V) : s k (A z w) = A z (s k w) := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  let := R.lieGroup_cover p hp (minSmoothness ℝ 3)
  let e := R.coverEnvelopingEquiv p hp
  let σ := π.compactFiniteSmoothAction 𝓘R
  change σ k (π.compactFiniteEnvelopingAction 𝓘R (e z) w) =
    π.compactFiniteEnvelopingAction 𝓘R (e z) (σ k w)
  rw [π.compactFiniteSmoothAction_enveloping 𝓘R, R.adjointEnveloping_cover_center p hp hR _ _ hz]

variable [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure]

include ν μ in
/-- The infinitesimal action of each central element is scalar. -/
theorem coverCompactFinite_center_scalar (hR : R.IsInnerType) (hP : IsMinimalParabolicPair P)
    (z : 𝔘) (hz : z ∈ R.envelopingCenter) : ∃ c : ℂ, ∀ v, A z v = c • v := by
  rcases subsingleton_or_nontrivial V with h | h
  · exact ⟨0, fun _ => Subsingleton.elim _ _⟩
  obtain ⟨W, hW, hZ, _, hgen⟩ := R.coverCompactFinite_exists_stableGenerators p hp π ν μ hR P
    (P.isMinimal_iff_isMinimalParabolicPair.mpr hP)
  have hne : W ≠ ⊥ := by
    intro hb
    let : Module 𝔘 V := Module.compHom V (A).toRingHom
    change Submodule.span 𝔘 (W : Set V) = ⊤ at hgen
    simp only [hb, Submodule.bot_coe, Submodule.span_zero_singleton] at hgen
    exact bot_ne_top hgen
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
  let f : Module.End ℂ W := (A z).restrict (hZ z hz)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue («K» := ℂ) («V» := W) f
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  let U := Module.End.eigenspace (A z) c
  have hwU : w.val ∈ U := Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hw.apply_eq_smul)
  have hK (k : K) (v : V) (hv : v ∈ U) : s k v ∈ U := by
    apply Module.End.mem_eigenspace_iff.mpr
    rw [← compact_commute_center hR k hz, Module.End.mem_eigenspace_iff.mp hv, map_smul]
  have hD (X : R.lieAlgebra) (v : V) (hv : v ∈ U) : D (1 ⊗ₜ[ℝ] X) v ∈ U := by
    let b := UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra) (1 ⊗ₜ[ℝ] X)
    have he := congrArg A (Subalgebra.mem_center_iff.mp hz b)
    rw [map_mul, map_mul] at he
    apply Module.End.mem_eigenspace_iff.mpr
    change A z (A b v) = c • A b v
    rw [← Module.End.mul_apply, ← he, Module.End.mul_apply, Module.End.mem_eigenspace_iff.mp hv,
      map_smul]
  rcases coverCompactFinite_eq_bot_or_eq_top ν μ hP U hK hD with hb | ht
  · rw [hb, Submodule.mem_bot] at hwU
    exact (hw.2 (Subtype.ext hwU)).elim
  exact ⟨c, fun v => Module.End.mem_eigenspace_iff.mp (show v ∈ U by rw [ht]; trivial)⟩

end Langlands.RealReductive.RealReductiveGroup
