import Langlands.Covering.CentralCoverUniformGrowthClosed
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-! # Countable derivative coordinates on the uniform-growth spaces -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Set TopologicalSpace Topology
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Covering.CentralCover

open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
  (AdelicEnvelopingAlgebra AdelicDifferentialCommutator)

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E]
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : Langlands.GroupScheme.MatrixRepresentation G (Fin N))
  (π : E →* AdelicGroupPoints F G) (σ : AdelicGroupPoints.rationalSubgroup F G →* E)
  (hN : 0 < N) (hrho : GroupScheme.IsClosedSubgroup rho) (R : ℝ) (L : Subgroup E)

local notation "𝔉" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
local notation "B" => lp (fun _ : E => ℂ) ∞
local notation "UEA" => AdelicEnvelopingAlgebra F G hsmooth

/-- At a fixed function, a weighted derivative is linear in the differential operator. -/
def UniformGrowthFrechetSpace.weightedDerivativeOperator (f : 𝔉) : UEA →ₗ[ℂ] B where
  toFun a := weightedDerivative hsmooth hcalc rho π σ hN hrho R L a f
  map_add' a b := by
    ext e
    simp only [lp.coeFn_add, Pi.add_apply, weightedDerivative_apply, map_add]
    change ((_ : ℂ) + _) * _ = _ + _
    rw [add_mul]
  map_smul' c a := by
    ext e
    simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, weightedDerivative_apply, map_smul]
    change (c * _) * _ = c * (_ * _)
    rw [mul_assoc]

/-- Restriction of the weighted derivative coordinates to a family of operators. -/
def UniformGrowthFrechetSpace.selectedDerivativeCoordinates (hπ : IsCoveringMap π)
    {I : Type*} (a : I → UEA) : 𝔉 →L[ℂ] (I → B) :=
  ContinuousLinearMap.pi fun i => weightedDerivativeCLM hsmooth hcalc rho π σ hN hrho R L hπ (a i)

variable [IsTopologicalGroup E]

/-- A spanning family of operators gives a closed embedding by weighted differentiation.
Every omitted coordinate is a finite linear combination of retained coordinates. -/
theorem UniformGrowthFrechetSpace.isClosedEmbedding_selectedDerivativeCoordinates
    (hπ : IsFiniteCentralCovering π) (hL : IsFiniteLevelSubgroup π L)
    {I : Type*} (a : I → UEA) (ha : Submodule.span ℂ (range a) = ⊤) :
    IsClosedEmbedding (selectedDerivativeCoordinates hsmooth hcalc rho π σ hN hrho R L
      hπ.isCoveringMap a) := by
  classical
  let D := derivativeCoordinates hsmooth hcalc rho π σ hN hrho R L hπ.isCoveringMap
  let C := selectedDerivativeCoordinates hsmooth hcalc rho π σ hN hrho R L hπ.isCoveringMap a
  let W := weightedDerivativeOperator hsmooth hcalc rho π σ hN hrho R L
  have hspan (b : UEA) : b ∈ Submodule.span ℂ (range a) := by rw [ha]; trivial
  have hcoords (b : UEA) : ∃ T : (I → B) →L[ℂ] B, ∀ f : 𝔉, T (C f) = W f b := by
    refine Submodule.span_induction (fun x hx => ?_) ?_ ?_ ?_ (hspan b)
    · obtain ⟨i, rfl⟩ := hx
      exact ⟨ContinuousLinearMap.proj i, fun _ => rfl⟩
    · exact ⟨0, fun f => by rw [zero_apply, map_zero]⟩
    · intro x y _ _ hx hy
      obtain ⟨Tx, hTx⟩ := hx
      obtain ⟨Ty, hTy⟩ := hy
      exact ⟨Tx + Ty, fun f => by rw [add_apply, hTx, hTy, map_add]⟩
    · intro c x _ hx
      obtain ⟨Tx, hTx⟩ := hx
      exact ⟨c • Tx, fun f => by rw [smul_apply, hTx, map_smul]⟩
  choose T hT using hcoords
  let Q : (I → B) →L[ℂ] (UEA → B) := ContinuousLinearMap.pi T
  have hD (f : 𝔉) : Q (C f) = D f := funext fun b => hT b f
  have hC (f : 𝔉) : (fun i => D f (a i)) = C f := rfl
  have hDind := isInducing_derivativeCoordinates hsmooth hcalc rho π σ hN hrho R L
    hπ.isCoveringMap
  have hDclosed := isClosed_range_derivativeCoordinates hsmooth hcalc rho π σ hN hrho R L hπ hL
  have hCind : IsInducing C := by
    apply IsInducing.of_comp C.continuous Q.continuous
    simpa only [show Q ∘ C = (D : 𝔉 → UEA → B) from funext hD] using hDind
  have hCinj : Function.Injective C := by
    intro f g hfg
    apply weightedDerivative_one_injective hsmooth hcalc rho π σ hN hrho R L
    change D f 1 = D g 1
    rw [← hD f, ← hD g, hfg]
  refine ⟨⟨hCind, hCinj⟩, ?_⟩
  have hrange : range C = Q ⁻¹' range D ∩ {y | (fun i => Q y (a i)) = y} := by
    ext y
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨⟨f, (hD f).symm⟩, ?_⟩
      change (fun i => Q (C f) (a i)) = C f
      rw [hD, hC]
    · rintro ⟨⟨f, hf⟩, hy⟩
      change D f = Q y at hf
      change (fun i => Q y (a i)) = y at hy
      exact ⟨f, by rw [← hC, hf, hy]⟩
  rw [hrange]
  exact (hDclosed.preimage Q.continuous).inter
    (isClosed_eq (continuous_pi fun i => (continuous_apply (a i)).comp Q.continuous) continuous_id)

/-- A countable spanning family of operators makes the uniform-growth space completely
metrizable in its derivative topology. -/
theorem UniformGrowthFrechetSpace.isCompletelyMetrizableSpace_of_countable_span
    (hπ : IsFiniteCentralCovering π) (hL : IsFiniteLevelSubgroup π L)
    {I : Type*} [Countable I] (a : I → UEA) (ha : Submodule.span ℂ (range a) = ⊤) :
    IsCompletelyMetrizableSpace 𝔉 :=
  (isClosedEmbedding_selectedDerivativeCoordinates hsmooth hcalc rho π σ hN hrho R L
    hπ hL a ha).IsCompletelyMetrizableSpace

end Langlands.Covering.CentralCover
