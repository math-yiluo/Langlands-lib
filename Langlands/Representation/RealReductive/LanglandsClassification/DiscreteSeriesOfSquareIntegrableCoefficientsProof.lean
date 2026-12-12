import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule
import Langlands.Representation.RealReductive.LanglandsClassification.DiscreteSeriesOfSquareIntegrableCoefficientsStatement
import Langlands.Representation.RealReductive.RightRegularCoefficientMap
import Langlands.Representation.RealReductive.GlobalizationIsometricIntertwiner
import Langlands.Representation.RealReductive.HilbertRepresentationTransport
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.HarishChandraHilbertIrreducibility
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.RightRegularSquareIntegrability
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.Representation.RealReductive.UnitaryGlobalizationProof
import Langlands.Representation.RealReductive.GKCompositionFactorSum
import Mathlib.Algebra.Module.Shrink
import Mathlib.Analysis.Normed.Module.Shrink
import Mathlib.Logic.Small.Basic

/-! # Discrete series from square-integrable coefficients: the proof -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology

namespace Langlands.RealReductive

open scoped InnerProductSpace TensorProduct
open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w' z

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

include 𝔸 in
/-- The space of a topologically irreducible Hilbert representation of a linear real reductive
group is separable, hence injects into `ℕ → ℝ` by the distances to a dense sequence. -/
theorem small_hilbertSpace_of_isIrreducible (R : RealReductiveGroup 𝔸 G)
    (H : HilbertRepresentation.{v, w} G) (hH : H.IsIrreducible) : Small.{0} H.Space := by
  let : SecondCountableTopology G := R.secondCountableTopology
  let : TopologicalSpace.SeparableSpace H.Space :=
    separableSpace_of_isTopologicallyIrreducible H.continuous_action hH
  let : Nontrivial H.Space := hH.1
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq H.Space
  apply small_of_injective (f := fun x (n : ℕ) => dist x (s n))
  intro x y heq
  have hDist : (fun t => dist x t) = fun t => dist y t :=
    hs.equalizer (continuous_const.dist continuous_id) (continuous_const.dist continuous_id)
      (funext fun n => congrFun heq n)
  exact dist_eq_zero.mp (by simpa only [dist_self] using congrFun hDist y)

/-- An irreducible unitary Hilbert representation `H` of `G` all of whose matrix coefficients are
square integrable on `⁰G` for a Haar measure is an irreducible discrete series; transported to
a carrier in any universe, it keeps its Harish-Chandra module up to equivalence. -/
theorem exists_isIrreducibleDiscreteSeries_of_memLp (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup)
    (hμ : μ.IsHaarMeasure) (H : HilbertRepresentation.{v, z} G) (hirr : H.IsIrreducible)
    (hunit : H.IsUnitary)
    (hL2 : ∀ x y : H.Space, MemLp (fun g : R.zeroGroup => ⟪x, H.action (g : G) y⟫_ℂ) 2 μ)
    (X : GKModule.{u, v, w'} R)
    (hX : X.IsEquivalent (GKModule.ofRepresentation H.toFrechet
      (harishChandraKAction R H.toFrechet) (harishChandraLieAction R H.toFrechet)
      (isHarishChandraModuleOf_harishChandra R H.toFrechet))) :
    ∃ σ : HilbertRepresentation.{v, w} G,
      let V := σ.toFrechet
      let Y := GKModule.ofRepresentation V (harishChandraKAction R V) (harishChandraLieAction R V)
        (isHarishChandraModuleOf_harishChandra R V)
      R.IsIrreducibleDiscreteSeries σ ∧ X.IsEquivalent Y := by
  let : Small.{0} H.Space := small_hilbertSpace_of_isIrreducible R H hirr
  let : Small.{w} H.Space := small_lift.{z, w, 0} H.Space
  let E := Shrink.{w} H.Space
  let l : E ≃ₗ[ℂ] H.Space := Shrink.linearEquiv ℂ H.Space
  let : InnerProductSpace ℂ E :=
    { toNormedSpace := inferInstance
      inner := fun x y => ⟪l x, l y⟫_ℂ
      norm_sq_eq_re_inner := fun x => InnerProductSpace.norm_sq_eq_re_inner (l x)
      conj_inner_symm := fun x y => InnerProductSpace.conj_inner_symm (l x) (l y)
      add_left := fun x y t => by
        change ⟪l (x + y), l t⟫_ℂ = ⟪l x, l t⟫_ℂ + ⟪l y, l t⟫_ℂ
        rw [l.map_add, inner_add_left]
      smul_left := fun x y c => by
        change ⟪l (c • x), l y⟫_ℂ = (starRingEnd ℂ) c * ⟪l x, l y⟫_ℂ
        rw [l.map_smul, inner_smul_left] }
  let L : E ≃ₗᵢ[ℂ] H.Space := { l with norm_map' := fun _ => rfl }
  let : CompleteSpace E := L.toIsometryEquiv.completeSpace
  let σ := H.transport (E := E) L.symm
  let j := H.transportEquiv (E := E) L.symm
  have hj := H.transportEquiv_intertwines L.symm
  have hjs := H.transportEquiv_symm_intertwines L.symm
  have hσ : σ.IsIrreducible := IsTopologicallyIrreducible.of_linearIsometryEquiv j hj hirr
  have hσu : σ.IsUnitary := HilbertRepresentation.IsUnitary.transport hunit L.symm
  let jL := (j.toContinuousLinearEquiv : H.Space →L[ℂ] σ.Space)
  let J := FrechetRepresentation.harishChandraSpaceEquivOfIntertwining R
    (π₁ := H.toFrechet) (π₂ := σ.toFrechet) j.toContinuousLinearEquiv hj
  refine ⟨σ, ⟨hσ, R.isAdmissible_of_isIrreducible_isUnitary σ hσ hσu, inferInstance,
    inferInstance, μ, hμ, fun g x y => hσu (g : G) x y, fun x _ y _ => ?_⟩,
    hX.trans ⟨J, fun k x => harishChandraMapOfIntertwiner_k R (π := H.toFrechet)
      (σ := σ.toFrechet) jL hj k x, fun Y x => harishChandraMapOfIntertwiner_lie R
      (π := H.toFrechet) (σ := σ.toFrechet) jL hj Y x⟩⟩
  have hcoeff : (fun g : R.zeroGroup => ⟪x, σ.action (g : G) y⟫_ℂ) =
      fun g : R.zeroGroup => ⟪j.symm x, H.action (g : G) (j.symm y)⟫_ℂ := by
    funext g
    rw [← hjs, LinearIsometryEquiv.inner_map_map]
  rw [hcoeff]
  exact hL2 _ _

section Transfer

variable {K : Type*} [Group K] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁] {V₂ : Type*} [AddCommGroup V₂] [Module ℂ V₂]

/-- Irreducibility of a `(𝔤, K)`-module passes along a linear equivalence intertwining both
actions. -/
theorem isIrreducibleGKModule_of_linearEquiv {ρ₁ : Representation ℂ K V₁}
    {π₁ : L →ₗ⁅ℂ⁆ Module.End ℂ V₁} {ρ₂ : Representation ℂ K V₂} {π₂ : L →ₗ⁅ℂ⁆ Module.End ℂ V₂}
    (e : V₁ ≃ₗ[ℂ] V₂) (hK : ∀ k x, e (ρ₁ k x) = ρ₂ k (e x))
    (hL : ∀ Y x, e (π₁ Y x) = π₂ Y (e x)) (h : IsIrreducibleGKModule ρ₁ π₁) :
    IsIrreducibleGKModule ρ₂ π₂ := by
  let : Nontrivial V₁ := h.1
  refine ⟨e.injective.nontrivial, fun W hWK hWL => ?_⟩
  have hc := h.2 (W.comap e.toLinearMap)
    (fun k x hx => by
      simp only [Submodule.mem_comap, LinearEquiv.coe_coe] at hx ⊢
      rw [hK]
      exact hWK k _ hx)
    (fun Y x hx => by
      simp only [Submodule.mem_comap, LinearEquiv.coe_coe] at hx ⊢
      rw [hL]
      exact hWL Y _ hx)
  rcases hc with hc | hc
  · left
    rw [eq_bot_iff]
    intro y hy
    have hy' : e.symm y ∈ W.comap e.toLinearMap := by
      simpa only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hy
    rw [hc, Submodule.mem_bot] at hy'
    rw [Submodule.mem_bot]
    simpa using congrArg e hy'
  · right
    rw [eq_top_iff]
    intro y _
    have hy' : e.symm y ∈ W.comap e.toLinearMap := by
      rw [hc]
      exact Submodule.mem_top
    simpa only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hy'

/-- Admissibility passes along a linear equivalence intertwining the actions of `K`. -/
theorem isAdmissibleGKModule_of_linearEquiv [TopologicalSpace K] {ρ₁ : Representation ℂ K V₁}
    {ρ₂ : Representation ℂ K V₂} (e : V₁ ≃ₗ[ℂ] V₂) (hK : ∀ k x, e (ρ₁ k x) = ρ₂ k (e x))
    (h : IsAdmissibleGKModule ρ₁) : IsAdmissibleGKModule ρ₂ := by
  intro d τ hτ
  have := h d τ hτ
  let Φ : ((Fin d → ℂ) →ₗ[ℂ] V₁) →ₗ[ℂ] ((Fin d → ℂ) →ₗ[ℂ] V₂) :=
    LinearMap.llcomp ℂ (Fin d → ℂ) V₁ V₂ e.toLinearMap
  have hle : gkIntertwiners ρ₂ d τ ≤ (gkIntertwiners ρ₁ d τ).map Φ := by
    intro T hT
    refine Submodule.mem_map.2 ⟨e.symm.toLinearMap ∘ₗ T, fun k x => ?_, ?_⟩
    · have hTk : T (Matrix.mulVec (τ k) x) = ρ₂ k (T x) := hT k x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hTk]
      apply e.injective
      rw [LinearEquiv.apply_symm_apply, hK, LinearEquiv.apply_symm_apply]
    · ext x
      simp [Φ]
  exact Submodule.finiteDimensional_of_le hle

end Transfer

section LieAction

variable {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁] {V₂ : Type*} [AddCommGroup V₂] [Module ℂ V₂]

/-- A subspace stable under `π(1 ⊗ Y)` for every `Y ∈ 𝔤` is stable under `π(Z)` for every
`Z ∈ 𝔤_ℂ = ℂ ⊗ 𝔤`. -/
theorem lieAction_mem_of_tmul_one (R : RealReductiveGroup 𝔸 G)
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V₁) (W : Submodule ℂ V₁)
    (h : ∀ (Y : R.lieAlgebra), ∀ x ∈ W, π ((1 : ℂ) ⊗ₜ[ℝ] Y) x ∈ W)
    (Z : R.complexLieAlgebra) {x : V₁} (hx : x ∈ W) : π Z x ∈ W := by
  induction Z using TensorProduct.inductionOn with
  | tmul c Y =>
    have hc : (c ⊗ₜ[ℝ] Y : R.complexLieAlgebra) = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, LinearMap.smul_apply]
    exact W.smul_mem c (h Y x hx)
  | add Z₁ Z₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply]
    exact W.add_mem h₁ h₂

/-- A linear map commuting with `π(1 ⊗ Y)` for every `Y ∈ 𝔤` commutes with `π(Z)` for every
`Z ∈ 𝔤_ℂ`. -/
theorem map_lieAction_of_tmul_one (R : RealReductiveGroup 𝔸 G)
    {π₁ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V₁}
    {π₂ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V₂} (f : V₁ →ₗ[ℂ] V₂)
    (hf : ∀ (Y : R.lieAlgebra) (x : V₁),
      f (π₁ ((1 : ℂ) ⊗ₜ[ℝ] Y) x) = π₂ ((1 : ℂ) ⊗ₜ[ℝ] Y) (f x))
    (Z : R.complexLieAlgebra) (x : V₁) : f (π₁ Z x) = π₂ Z (f x) := by
  induction Z using TensorProduct.inductionOn with
  | tmul c Y =>
    have hc : (c ⊗ₜ[ℝ] Y : R.complexLieAlgebra) = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, hf]
  | add Z₁ Z₂ h₁ h₂ =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, h₁, h₂]

end LieAction

/-- The isomorphism `e` of a unitary globalization carries the `K`-action to the action of `K`
on the Harish-Chandra space. -/
theorem IsUnitaryGlobalization.map_compactAction {R : RealReductiveGroup 𝔸 G}
    {V : Type w} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ R.maximalCompact V}
    {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} {b : Langlands.InvariantPositiveForm ρ}
    {H : HilbertRepresentation.{v, w} G} {e : V ≃ₗ[ℂ] harishChandraSpace R H.toFrechet}
    (hHe : IsUnitaryGlobalization R ρ π b H e) (k : R.maximalCompact) (x : V) :
    e (ρ k x) = harishChandraKAction R H.toFrechet k (e x) :=
  Subtype.ext (hHe.2.1 k x)

/-- The isomorphism `e` of a unitary globalization carries the `𝔤_ℂ`-action to the action of
`𝔤_ℂ` on the Harish-Chandra space. -/
theorem IsUnitaryGlobalization.map_lieAction {R : RealReductiveGroup 𝔸 G}
    {V : Type w} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ R.maximalCompact V}
    {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} {b : Langlands.InvariantPositiveForm ρ}
    {H : HilbertRepresentation.{v, w} G} {e : V ≃ₗ[ℂ] harishChandraSpace R H.toFrechet}
    (hHe : IsUnitaryGlobalization R ρ π b H e) (Z : R.complexLieAlgebra) (x : V) :
    e (π Z x) = harishChandraLieAction R H.toFrechet Z (e x) :=
  map_lieAction_of_tmul_one R e.toLinearMap (fun Y x => Subtype.ext (by
    rw [harishChandraLieAction_tmul, one_smul]
    exact hHe.2.2.1 Y x)) Z x

/-- **Square-integrable coefficients give a discrete series** (Borel–Wallach 2000, IV.1.9,
printed pp. 77–78, in the case `⁰G = G`). -/
theorem discreteSeriesOfSquareIntegrableCoefficients (R : RealReductiveGroup 𝔸 G) :
    DiscreteSeriesOfSquareIntegrableCoefficientsStatement.{u, v, w, w', z} R := by
  intro hR hZ _ _ μ hμ X hXirr hXadm π ρ dπ h hXeq hL2
  -- measure-theoretic instances on `⁰G`
  have := hμ
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  have := R.isMulRightInvariant_zeroGroup_haar hR μ
  have := R.isInvInvariant_zeroGroup_haar hR μ
  let : TopologicalSpace.PseudoMetrizableSpace
      (Matrix (Fin (Module.finrank ℝ 𝔸)) (Fin (Module.finrank ℝ 𝔸)) ℂ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace
      (Fin (Module.finrank ℝ 𝔸) → Fin (Module.finrank ℝ 𝔸) → ℂ))
  let : TopologicalSpace.PseudoMetrizableSpace G :=
    R.isEmbedding_complexMatrixRealization.isInducing.pseudoMetrizableSpace
  let : TopologicalSpace.PseudoMetrizableSpace R.zeroGroup :=
    TopologicalSpace.PseudoMetrizableSpace.subtype _
  let : SigmaCompactSpace R.zeroGroup := sigmaCompactSpace_of_locallyCompact_secondCountable
  -- `⁰G = G`: the inclusion `ι` and its inverse `φ`
  let ι : R.zeroGroup →* G := R.zeroGroup.subtype
  have hι : Continuous ι := continuous_subtype_val
  have hmem : ∀ g : G, g ∈ R.zeroGroup := fun g => hZ ▸ Subgroup.mem_top g
  let φ : G →* R.zeroGroup :=
    { toFun := fun g => ⟨g, hmem g⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφ : Continuous φ := continuous_id.subtype_mk _
  have hιφ : ∀ g, ι (φ g) = g := fun _ => rfl
  -- the Harish-Chandra module `V` of `π`, irreducible and admissible as `X` is
  obtain ⟨eX, heXK, heXL⟩ := id hXeq
  have hVirr : IsIrreducibleGKModule ρ dπ :=
    isIrreducibleGKModule_of_linearEquiv eX heXK heXL hXirr
  have hVadm : IsAdmissibleGKModule ρ := isAdmissibleGKModule_of_linearEquiv eX heXK hXadm
  let : Nontrivial (harishChandraSpace R π.toFrechet) := hVirr.1
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : harishChandraSpace R π.toFrechet)
  let x₀' : π.Space := (x₀ : π.toFrechet.Space)
  have hL2' : ∀ u : harishChandraSpace R π.toFrechet,
      MemLp (coefficientAlong π ι x₀' (u : π.toFrechet.Space)) 2 μ := fun u => hL2 x₀ u
  -- the coefficient map `A : V → L²(⁰G)`, `A u = ⟪x₀, π(·) u⟫`
  let A : harishChandraSpace R π.toFrechet →ₗ[ℂ] Lp ℂ 2 μ :=
    coefficientLpOn μ π ι x₀' (harishChandraSpace R π.toFrechet) fun u hu => hL2' ⟨u, hu⟩
  have hA : ∀ u : harishChandraSpace R π.toFrechet,
      A u = coefficientLp μ π ι x₀' (u : π.toFrechet.Space) :=
    fun _ => rfl
  let H₂ := rightRegularAlong μ φ hφ
  have hAK : ∀ (k : R.maximalCompact) (x : harishChandraSpace R π.toFrechet),
      H₂.action (k : G) (A x) = A (ρ k x) := by
    intro k x
    have h1 : (ρ k x : π.toFrechet.Space) = π.action (k : G) (x : π.toFrechet.Space) := h.1 k x
    rw [rightRegularAlong_action_apply, hA, hA, h1,
      coefficientLp_action hιφ x₀' (hL2' x) (k : G)]
  have hAL : ∀ (Y : R.lieAlgebra) (x : harishChandraSpace R π.toFrechet),
      HasLieDerivativeFrechet R H₂.toFrechet Y (A x) (A (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) x)) := by
    intro Y x
    have h1 : (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) x : π.toFrechet.Space) =
        lieDerivativeFrechet R π.toFrechet Y x :=
      h.2.1 Y x
    have hd : HasLieDerivativeFrechet R π.toFrechet Y (x : π.toFrechet.Space)
        (lieDerivativeFrechet R π.toFrechet Y x) :=
      hasLieDerivativeFrechet_of_mem (HarishChandraSpace.smooth x.2) Y
    have hu' : MemLp (coefficientAlong π ι x₀' (lieDerivativeFrechet R π.toFrechet Y x)) 2 μ := by
      rw [← h1]
      exact hL2' _
    rw [hA, hA, h1]
    exact hasLieDerivativeFrechet_coefficientLp R hι hφ hιφ x₀' hd (hL2' x) hu'
  -- `A` is injective: its kernel is a `(𝔤, K)`-submodule not containing `x₀`
  have hAinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    have hkerK : ∀ (k : R.maximalCompact), ∀ x ∈ LinearMap.ker A, ρ k x ∈ LinearMap.ker A := by
      intro k x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [← hAK, hx]
      exact map_zero (H₂.action (k : G))
    have hkerL : ∀ (Y : R.lieAlgebra), ∀ x ∈ LinearMap.ker A,
        dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) x ∈ LinearMap.ker A := by
      intro Y x hx
      have hd := hAL Y x
      rw [LinearMap.mem_ker.mp hx] at hd
      have h0 : Tendsto (fun t : ℝ => t⁻¹ • (H₂.toFrechet.action (R.exp (t • Y)) 0 - 0))
          (𝓝[≠] 0) (𝓝 0) := by
        simp only [map_zero, sub_zero, smul_zero]
        exact tendsto_const_nhds
      exact LinearMap.mem_ker.mpr (tendsto_nhds_unique (X := H₂.toFrechet.Space) hd h0)
    rcases hVirr.2 (LinearMap.ker A) hkerK
      (fun Z x hx => lieAction_mem_of_tmul_one R dπ _ hkerL Z hx) with hk | hk
    · exact hk
    · exfalso
      have hx0 : A x₀ = 0 := LinearMap.mem_ker.mp (hk ▸ Submodule.mem_top)
      have hx0' : (hL2' x₀).toLp _ = 0 := (coefficientLp_of_memLp (hL2' x₀)).symm.trans hx0
      have hae : coefficientAlong π ι x₀' x₀' =ᵐ[μ] 0 := by
        filter_upwards [(hL2' x₀).coeFn_toLp, Lp.coeFn_zero ℂ 2 μ] with z h1 h2
        rw [← h1, hx0']
        exact h2
      have hfun := (Continuous.ae_eq_iff_eq μ (continuous_coefficientAlong π hι x₀' x₀')
        continuous_zero).mp hae
      have h1 := congrFun hfun 1
      simp only [coefficientAlong, map_one, one_apply_eq_self, Pi.zero_apply] at h1
      have h2 : x₀' = 0 := (inner_self_eq_zero (𝕜 := ℂ) (E := π.Space)).mp h1
      exact hx₀ (Subtype.ext h2)
  -- the invariant positive form `b(x, y) = ⟪A x, A y⟫`, skew under `𝔤`
  let b : Langlands.InvariantPositiveForm ρ :=
    { inner := fun x y => ⟪A x, A y⟫_ℂ
      conj_inner_symm := fun x y => inner_conj_symm (A x) (A y)
      re_inner_nonneg := fun x => inner_self_nonneg
      add_left := fun x y t => by
        change ⟪A (x + y), A t⟫_ℂ = ⟪A x, A t⟫_ℂ + ⟪A y, A t⟫_ℂ
        rw [map_add, inner_add_left]
      smul_left := fun x y c => by
        change ⟪A (c • x), A y⟫_ℂ = (starRingEnd ℂ) c * ⟪A x, A y⟫_ℂ
        rw [map_smul, inner_smul_left]
      definite := fun x hx => hAinj (by rw [map_zero]; exact inner_self_eq_zero.mp hx)
      invariant := fun k x y => by
        change ⟪A (ρ k x), A (ρ k y)⟫_ℂ = ⟪A x, A y⟫_ℂ
        rw [← hAK, ← hAK]
        exact isUnitary_rightRegularAlong φ hφ (k : G) (A x) (A y) }
  have hb : ∀ (Y : R.lieAlgebra) (x y : harishChandraSpace R π.toFrechet),
      b.inner (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y + b.inner x (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) y) = 0 :=
    fun Y x y => inner_add_inner_eq_zero_of_hasLieDerivativeFrechet (R := R)
      (isUnitary_rightRegularAlong φ hφ) (hAL Y x) (hAL Y y)
  have hfg : IsFinitelyGeneratedGKModule ρ dπ := by
    refine ⟨{x₀}, Set.finite_singleton _, fun W hs hWK hWL => ?_⟩
    rcases hVirr.2 W hWK hWL with hW | hW
    · have hxW : x₀ ∈ W := hs rfl
      rw [hW, Submodule.mem_bot] at hxW
      exact absurd hxW hx₀
    · exact hW
  -- the unitary globalization `H` of `(V, b)` and the isometric intertwiner `H → L²(⁰G)`
  obtain ⟨⟨H, e, hHe⟩, -⟩ := unitaryGlobalization.{u, v, z} 𝔸 G R
    (harishChandraSpace R π.toFrechet) ρ dπ h.2.2 hVadm hfg b hb
  obtain ⟨U, hU, -⟩ := IsUnitaryGlobalization.exists_linearIsometry_intertwiner R h.2.2 hVadm hb
    hHe H₂ (isUnitary_rightRegularAlong φ hφ) A (fun _ _ => rfl) hAK hAL
  have hHCirr : IsIrreducibleGKModule (harishChandraKAction R H.toFrechet)
      (harishChandraLieAction R H.toFrechet) :=
    isIrreducibleGKModule_of_linearEquiv e hHe.map_compactAction hHe.map_lieAction hVirr
  have hHirr : H.IsIrreducible := HilbertRepresentation.isIrreducible_of_harishChandra R hHe.1 hHCirr
  -- restrict `H` to `⁰G` and apply the square-integrability criterion
  let HZ : HilbertRepresentation.{v, z} R.zeroGroup :=
    { Space := H.Space
      action := H.action.comp ι
      continuous_action := H.continuous_action.comp (hι.prodMap continuous_id) }
  have hirrZ : HZ.IsIrreducible :=
    ⟨hHirr.1, fun W hW hst => hHirr.2 W hW fun g w hw => hst (φ g) w hw⟩
  have hunitZ : HZ.IsUnitary := fun g x y => hHe.1 (g : G) x y
  have hT : (U.toContinuousLinearMap : H.Space →L[ℂ] Lp ℂ 2 μ) ≠ 0 := by
    intro h0
    let : Nontrivial H.Space := hHirr.1
    obtain ⟨y, hy⟩ := exists_ne (0 : H.Space)
    have hUy : ‖U y‖ = 0 := by
      have h1 : (U.toContinuousLinearMap : H.Space →L[ℂ] Lp ℂ 2 μ) y = 0 := by
        rw [h0, zero_apply]
      exact (congrArg norm h1).trans norm_zero
    exact hy (norm_eq_zero.mp ((U.norm_map y).symm.trans hUy))
  have hL2H : ∀ x y : H.Space, MemLp (fun g : R.zeroGroup => ⟪x, H.action (g : G) y⟫_ℂ) 2 μ :=
    fun x y => rightRegularSquareIntegrability μ HZ U.toContinuousLinearMap hirrZ hunitZ hT
      (fun g x => hU (g : G) x) x y
  exact exists_isIrreducibleDiscreteSeries_of_memLp R μ hμ H hHirr hHe.1 hL2H X
    (hXeq.trans ⟨e, hHe.map_compactAction, hHe.map_lieAction⟩)

end Langlands.RealReductive
