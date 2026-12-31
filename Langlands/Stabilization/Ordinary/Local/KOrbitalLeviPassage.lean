import Langlands.Stabilization.Ordinary.Local.KOrbitalTaylorDetection
import Langlands.Stabilization.Local.WeightedReal.KRealDetermination

/-! # Regular sums and singular evaluation for equisingular real Levi classes -/

noncomputable section
open Filter Topology Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital
open Langlands.Stabilization.Local.WeightedReal
open scoped TensorProduct SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] KOrbital.Component.norm KOrbital.Component.normedSpace

variable {K : MW.KSpace} {L : MW.KLeviSpace K} {B : ∀ i, L.Cover i}
  (R : L.InducedSpace B) (C : KOrbital.Data R.toKSpace)

/-- Prescribed regular data need only give the normalized evaluations at
Levi indices which are also strongly regular in the ambient component. -/
def kCommonData (F : Module.Dual ℂ (kEquiGeom R C ⊗[ℂ] DualMes C))
    (v : (Σ i, Regular (R.toKSpace.θ i)) → ℂ) : Prop :=
  ∀ p ∈ kCommonRegular R, ∀ δ : kEquiGeom R C,
    δ.val.toLinearMap = (invariant C).tests.eval p →
    F (δ ⊗ₜ[ℂ] (coord C).toLinearMap) = v p

/-- Every active point is eventually common regular and approaches the
specified semisimple fibre, component by component. -/
def kLeviApproach {A : Type} (s : kEquiIndex L)
    (W : A → ℝ → (Σ i, Regular (R.toKSpace.θ i)) →₀ ℂ) : Prop :=
  ∀ a, (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ (W a t).support, p ∈ kCommonRegular R) ∧
    ∀ i : L.support,
      letI := (C i).affine
      letI := (C i).finiteType
      ∀ V ∈ 𝓝ˢ (overSemisimple (R.toKSpace.θ i) (part (kEquiOrbit R s) i) :
      Set (C i).orbital.X), ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ p : Regular (R.toKSpace.θ i), ⟨i, p⟩ ∈ (W a t).support → p.val ∈ V

/-- Comparison of the two locally represented expressions on a single
measured summand using only the difference of their regular sums. -/
def kLeviComparison {A : Type} (s : kEquiIndex L)
    (W : A → ℝ → (Σ i, Regular (R.toKSpace.θ i)) →₀ ℂ) : Prop :=
  ∀ F G v u, kEquiLocal R C F → kEquiLocal R C G → kCommonData R C F v → kCommonData R C G u →
    (∀ a, kRightFlat (kOrbitalSum (W a) v - kOrbitalSum (W a) u)) →
    F.comp (kGeomInclude C (kEquiOrbit R) s) = G.comp (kGeomInclude C (kEquiOrbit R) s)

/-- The Taylor formula on one geometric input using only common regular data. -/
def kLeviFormula {A : Type} (s : kEquiIndex L)
    (W : A → ℝ → (Σ i, Regular (R.toKSpace.θ i)) →₀ ℂ)
    (d : geomOver C (kEquiOrbit R s)) (c : (A × ℕ) →₀ ℂ) : Prop :=
  ∀ F v, kEquiLocal R C F → kCommonData R C F v →
    (∃ g : A → ℝ → ℂ, ∀ a, kOrbitalExpansion (W a) v (g a)) ∧
    ∀ (g : A → ℝ → ℂ), (∀ a, kOrbitalExpansion (W a) v (g a)) → ∀ m : DualMes C,
      F (kGeomInclude C (kEquiOrbit R) s (d ⊗ₜ[ℂ] m)) = m (vector C) * kTaylorSum c g

/-- The comparison uses no smooth extension assumption. For detecting
families with the additional Taylor hypotheses there is an explicit formula. -/
def KOrbitalLeviPassageStatement : Prop :=
  ∀ (K : MW.KSpace) (L : MW.KLeviSpace K) (B : ∀ i, L.Cover i)
    (R : L.InducedSpace B) (C : KOrbital.Data R.toKSpace),
    (∀ i : L.support, FiniteGeometricOuterOrder (K.θ i.val)) →
    (∀ p ∈ kCommonRegular R, ∃! δ : kEquiGeom R C,
      δ.val.toLinearMap = (invariant C).tests.eval p) ∧
    (∀ F, ∃ v, kCommonData R C F v) ∧
    ∀ (s : kEquiIndex L) (A : Type) (W : A → ℝ → (Σ i, Regular (R.toKSpace.θ i)) →₀ ℂ),
      kLeviApproach R C s W → kTaylorDetection C (kEquiOrbit R s) W →
      kLeviComparison R C s W ∧
      ((∀ i, FiniteDimensional ℝ (C i).V) →
        (∀ i, OrbitRepresentatives (R.toKSpace.θ i) (part (kEquiOrbit R s) i)) →
        (invariant C).Coefficients.{0,0,0,0} (locus (kEquiOrbit R s)) →
        kTaylorSampling C (kEquiOrbit R s) W →
        ∀ d : geomOver C (kEquiOrbit R s), ∃ c, kLeviFormula R C s W d c)

end Langlands.Stabilization.Ordinary.Local
