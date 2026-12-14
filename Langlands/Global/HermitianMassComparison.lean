import Langlands.Global.HermitianOrbitMass
import Langlands.Global.HermitianFrameSupport

/-! # Two distinguished masses in the Hermitian comparison -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal Pointwise

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
variable {d : ℕ} (b : Basis (Fin d) ℚ (B × B × B))
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology
local notation "H" => adelicFrameUnitary σ a
local notation "j" => frameUnitaryDiagonal σ a
open LeftCosetSpace
local notation "T" => adelicUnitaryAction σ a

/-- The transformation laws for frame tests, together with a reduction of
positive dilations followed by real modulation to a compact family and a cusp. -/
def HasReducedFrameTests (L : Submodule ℤ B) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : LocallyCompactSpace G)
    (w : G) (n : Dual ℚ B → G) (C : Set G) (τ : ℝ → G) (D : ℝˣ → Dual ℝ A → G)
    (F : SchwartzMap X ℂ → G → Z → ℂ), IsCompact C ∧
    (∀ t : ℝˣ, 0 < (t : ℝ) → ∀ u, ∃ γ ∈ Subgroup.closure (frameGenerators w n),
      ∃ s : ℝ, 1 ≤ s ∧ ∃ k ∈ C, D t u = γ * (τ s * k)) ∧
    IsFrameTestOrbit b σ a L w n C τ D F

variable [IsSimpleRing B]
variable {r : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
    {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

/-- The isotropic and anisotropic stabilizer masses both equal the
ambient covolume under reduction and the two rectangle normalizations. -/
theorem IsNormalizedFrameFamily.distinguished_masses
    (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (μ : Measure H) [μ.IsHaarMeasure] {v : ℝ≥0∞}
    (hμ : HasFiniteDomainMass (j).range μ v)
    (hf : ∀ t, t ≠ 0 → t ≠ a → HasFiniteFrameStabilizerVolume σ a t)
    {m₀ m₁ : ℝ}
    (h₀ : HasFrameOrbitRectangle σ a j μ T 0 (adelicFrameFiber σ a dx dw dy ν 0) m₀)
    (h₁ : HasFrameOrbitRectangle σ a j μ T a (adelicFrameFiber σ a dx dw dy ν a) m₁)
    (L : Submodule ℤ B) [Submodule.IsLattice ℚ L] (h1 : (1 : B) ∈ L)
    (hr : HasReducedFrameTests σ a b L) : m₀ = v.toReal ∧ m₁ = v.toReal := by
  obtain ⟨G, _, _, _, w, n, C, τ, D, F, hC, hcover, horbit⟩ := hr
  obtain ⟨m, hm₀, hm₁, hu⟩ := h.exists_unfolding σ a c b ha hσ hdiv μ hμ hf h₀ h₁
  have hd := isDiscrete_frameUnitaryDiagonal σ a
  have : IsFiniteMeasure (μ.restrict (frameUnitaryDomain σ a)) := by
    constructor
    rw [Measure.restrict_apply_univ,frameUnitaryDomain,hμ.mass _ hd μ]
    exact lt_top_iff_ne_top.mpr hμ.1
  have he := hu.masses_eq b σ a dx dw dy ν m _ _ _ c h hσ ha hdiv L h1 w n C hC τ D hcover F horbit
  rw [hm₀, hm₁, measureReal_def, Measure.restrict_apply_univ, frameUnitaryDomain, hμ.mass _ hd μ] at he
  exact he.symm

end Langlands.Global.WeilSiegel
