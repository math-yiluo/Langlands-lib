import Langlands.Stabilization.Local.WeightedReal.ContinuedWeight
import Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitStatement
import Langlands.Stabilization.Local.WeightedReal.SobolevWeight
import Langlands.Stabilization.Local.WeightedReal.KTypeTrace
import Langlands.Representation.RealReductive.InfinitesimalFactorialBound
import Langlands.Representation.RealReductive.HarishChandraManifoldEnvelopingAction

/-! # From complex circle estimates on compact types to smooth weights -/

noncomputable section

open Filter Metric Langlands Langlands.Analysis Langlands.Analysis.IsotypicBlockTrace
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
  Langlands.RealReductive Langlands.RealReductive.InfinitesimalBound
  Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers OperatorNormalization BanachWeight
open scoped Topology ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w r s

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 1400000 in
/-- Holomorphic circle bounds with polynomial loss in the compact Casimir
control the maximal graph of the continued weight on all smooth vectors. -/
def CircleSobolevStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (l : ℕ) (Y : Module.Basis (Fin l) ℝ R.lieAlgebra)
    (s₀ : Fin l → ℝ), IsAdapted Y s₀ →
    ∀ (π : HilbertRepresentation.{v,w} G), π.IsUnitary →
    ∀ ha : IsAdmissibleLC π.action R.maximalCompact,
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := R.lieGroup ∞
    letI := R.lieGroup (minSmoothness ℝ 3)
    let K := R.maximalCompact
    let F : Submodule ℂ π.Space := kFiniteVectors π.toFrechet.linearRepresentation K
    let ρ : Representation ℂ K F := FiniteVectors.representation
      (π.toFrechet.linearRepresentation.comp K.subtype)
    let j := Submodule.inclusion (R.compactFinite_le_smoothVectors π ha)
    let z := 1 - R.casimir Y (kWeight s₀)
    let Z := fun u => SmoothVectorManifold.envelopingAction 𝓘(ℝ, R.lieAlgebra) π.action
      (R.expChartEnvelopingEquiv u)
    ∃ ss : IsSemisimpleModule (MonoidAlgebra ℂ K) ρ.asModule,
      letI := ss
      let I := KFiniteDual.Block ρ
      let p := fun i : I => KFiniteDual.proj i
      ∃ hp : IsBlockFamily ρ p,
        letI := hp.fin
        ∃ (ℓ : ∀ i, π.Space →L[ℂ] (p i).range) (c : I → ℝ),
        (∀ i (x : F), (ℓ i x).val = p i x) ∧ (∀ i, 1 ≤ c i) ∧
        (∀ i (x : (p i).range), Z z (j x.val) = (c i : ℂ) • j x.val) ∧
        ∀ {E : Type r} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
          (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ → IsLeviSpace Φ a →
        ∀ A : Finset E, A ⊆ Φ → (∀ α ∈ A, restrictedRoot a α ≠ 0) →
        ∀ r₁ r₂ : E → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r₁ α) (r₂ α)) →
        ∀ {J : I → Finset E → Type s} [∀ i S, NormedAddCommGroup (J i S)]
          [∀ i S, InnerProductSpace ℂ (J i S)]
          (N : ∀ i S, StrongDual ℝ a → (p i).range ≃ₗᵢ[ℂ] J i S),
          (∀ i, RankOneTransitions (H := ↥(p i).range) Φ a (N i)) →
          (∀ i, ∀ S ∈ parabolics Φ a, ∀ u, AnalyticOnNhd ℝ (fun x => N i S x u) Set.univ) →
        ∀ (x ξ : StrongDual ℝ a), ξ ∈ regular Φ a →
        ∀ (m n : ℕ) (L : ℝ) (C : Finset E → ℝ), 0 < L → (∀ S ∈ parabolics Φ a, 0 ≤ C S) →
          let radius := fun i => (L * c i ^ m)⁻¹
          let B := fun i => canonicalBlock (H := ↥(p i).range) a A r₁ r₂ (N i) x 1 1
          (∀ i, ∃ H : Finset E → ℂ → ((p i).range →L[ℂ] (p i).range),
            (∀ S ∈ parabolics Φ a, AnalyticOnNhd ℂ (H S) (closedBall 0 (radius i))) ∧
            (∀ S ∈ parabolics Φ a, ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), H S t = B i S (t • ξ)) ∧
            (∀ S ∈ parabolics Φ a, ∀ u ∈ sphere (0 : ℂ) (radius i), ‖H S u‖ ≤ C S * c i ^ n)) →
          let M := fun i => continuedWeight (H := ↥(p i).range) Φ a A r₁ r₂ (N i) x
          let d := Module.finrank ℝ (relativeSpace Φ a)
          let b := L ^ d * ∑ S ∈ parabolics Φ a, ‖(theta a S ξ)⁻¹‖ * C S
          let q := n + m * d
          ∃ (D : Submodule ℂ π.Space) (W : D →ₗ[ℂ] π.Space),
            IsClosedWeight D W ∧ F ≤ D ∧
            (∀ x y : π.Space, (∃ hx : x ∈ D, W ⟨x, hx⟩ = y) ↔ ∀ i, ℓ i y = M i (ℓ i x)) ∧
            FiniteSobolevBound R π D W (z ^ q) b ∧
            ∃ T : π.Space →L[ℂ] π.Space, ‖T‖ ≤ b ∧
              ∀ v : Archimedean.smoothVectors 𝓘(ℝ, R.lieAlgebra) π.action,
                ∃ hv : v.val ∈ D, W ⟨v.val, hv⟩ = T (Z (z ^ q) v).val

end Langlands.Stabilization.Local.WeightedReal
