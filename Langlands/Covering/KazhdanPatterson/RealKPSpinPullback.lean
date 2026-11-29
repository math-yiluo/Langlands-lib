import Langlands.Covering.KazhdanPatterson.RealCoverTopology
import Langlands.Covering.KazhdanPatterson.RealSpinRootComparison

/-! # The determinant pullback of the real spin covering -/

namespace Langlands.GroupExtensionPushout.Section

open NormalizedTwoCocycle.Extension (inl sectionMap inl_mul_sectionMap)
attribute [local instance] trivialCoefficientAction

universe u v

variable {G A : Type u} {W : Type v} [Group G] [Group W] [CommGroup A]
  {q : W →* G} (s : Section q) (ρ : q.ker ≃* A) (hc : q.ker ≤ Subgroup.center W)

/-- When the coefficient map is an isomorphism, the section coordinates are a group isomorphism. -/
noncomputable def centralCoordinateEquiv : W ≃* (s.centralCocycle ρ.toMonoidHom hc).Extension := by
  let f := s.centralPushoutHom ρ.toMonoidHom hc
  apply MulEquiv.ofBijective f
  constructor
  · intro x y h
    have hr : q x = q y := congrArg NormalizedTwoCocycle.Extension.right h
    have hl : s.kernelPart x = s.kernelPart y := ρ.injective (congrArg NormalizedTwoCocycle.Extension.left h)
    have hk : x * (s (q x))⁻¹ = y * (s (q y))⁻¹ := congrArg Subtype.val hl
    rw [hr] at hk
    exact mul_right_cancel hk
  · intro z
    refine ⟨(ρ.symm z.left).val * s z.right, ?_⟩
    change f ((ρ.symm z.left).val * s z.right) = z
    rw [map_mul]
    change s.centralPushoutHom ρ.toMonoidHom hc (ρ.symm z.left).val *
      s.centralPushoutHom ρ.toMonoidHom hc (s z.right) = z
    rw [centralPushoutHom_kernel, centralPushoutHom_section, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply, inl_mul_sectionMap]

@[simp]
theorem centralCoordinateEquiv_right (x : W) : (s.centralCoordinateEquiv ρ hc x).right = q x := rfl

@[simp]
theorem centralCoordinateEquiv_kernel (x : q.ker) :
    s.centralCoordinateEquiv ρ hc x.val = inl (s.centralCocycle ρ.toMonoidHom hc) (ρ x) :=
  s.centralPushoutHom_kernel ρ.toMonoidHom hc x

end Langlands.GroupExtensionPushout.Section

namespace Langlands.KazhdanPatterson

open GroupExtensionPushout (Section)
open KTheory (realQuadraticHilbertSymbol)
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (projection inl)
open Topology

attribute [local instance] trivialCoefficientAction

variable (r : ℕ)

local notation "SL" => (SpecialLinearGroup (Fin (r + 1)) ℝ)
local notation "p" => (realSLSpinProjection (r + 1))
local notation "ρ" => (MulEquiv.symm (realSLSpinKernelEquiv (r + 1)))
local notation "hc" => (realSLSpinKernel_central (r + 1))

private noncomputable def steinbergSection : Section (typeASteinbergProjection r ℝ) :=
  Section.ofSurjective (typeASteinbergProjection_surjective r ℝ)

/-- The normalized section obtained by lifting the chosen Steinberg section into the spin cover. -/
noncomputable def realSpinSection : Section p where
  toFun g := realSpinSteinbergHom r (steinbergSection r g)
  right_inv g := by
    change ((p).comp (realSpinSteinbergHom r)) (steinbergSection r g) = g
    rw [realSpinSteinbergHom_projection, Section.map_apply]
  normalized := by rw [Section.map_one, map_one]

/-- The real special-linear spin cocycle in normalized section coordinates. -/
noncomputable def realSpinSLCocycle : CentralTwoCocycle SL (rootsOfUnity 2 ℝ) :=
  (realSpinSection r).centralCocycle (ρ).toMonoidHom hc

local notation "σ" => (realSpinSLCocycle r)
local notation "E" => (NormalizedTwoCocycle.Extension (realSpinSLCocycle r))

/-- The coordinate equivalence of the actual spin extension. -/
noncomputable def realSpinSLCoordinateEquiv : RealSLSpin (r + 1) ≃* E :=
  (realSpinSection r).centralCoordinateEquiv ρ hc

/-- The real spin topology in cocycle coordinates. -/
@[instance_reducible]
noncomputable def realSpinSLCocycleTopology : TopologicalSpace E :=
  TopologicalSpace.induced (realSpinSLCoordinateEquiv r).symm inferInstance

private noncomputable def spinCoordinateHomeomorph :
    letI : TopologicalSpace E := realSpinSLCocycleTopology r
    E ≃ₜ RealSLSpin (r + 1) := by
  letI : TopologicalSpace E := realSpinSLCocycleTopology r
  exact {
    __ := (realSpinSLCoordinateEquiv r).symm.toEquiv
    continuous_toFun := continuous_induced_dom
    continuous_invFun := by
      apply continuous_induced_rng.mpr
      let e := realSpinSLCoordinateEquiv r
      have h : (e.symm : E → RealSLSpin (r + 1)) ∘ e = id := funext e.symm_apply_apply
      change Continuous ((e.symm : E → RealSLSpin (r + 1)) ∘ e)
      rw [h]
      exact continuous_id }

private theorem realSpinSLCocycle_isTopologicalGroup :
    @IsTopologicalGroup E (realSpinSLCocycleTopology r) _ := by
  let : TopologicalSpace E := realSpinSLCocycleTopology r
  exact Topology.IsInducing.isTopologicalGroup (realSpinSLCoordinateEquiv r).symm ⟨rfl⟩

private theorem realSpinSLCocycle_isCoveringMap :
    @IsCoveringMap E SL (realSpinSLCocycleTopology r) _ (projection σ) := by
  let : TopologicalSpace E := realSpinSLCocycleTopology r
  have h := (realSLSpinProjection_isCoveringMap (r + 1)).comp_homeomorph (spinCoordinateHomeomorph r)
  have he : (p : RealSLSpin (r + 1) → SL) ∘ spinCoordinateHomeomorph r = projection σ := by
    funext x
    change p ((realSpinSLCoordinateEquiv r).symm x) = x.right
    have hx := (realSpinSection r).centralCoordinateEquiv_right ρ hc ((realSpinSLCoordinateEquiv r).symm x)
    change ((realSpinSLCoordinateEquiv r) ((realSpinSLCoordinateEquiv r).symm x)).right = _ at hx
    rw [MulEquiv.apply_symm_apply] at hx
    exact hx.symm
  rw [he] at h
  exact h

/-- The real spin cocycle equals the pushout cocycle for its Steinberg coefficient map. -/
theorem realSpinSLCocycle_eq_pushout
    (hSt : (typeASteinbergProjection r ℝ).ker ≤ Subgroup.center (TypeASteinbergGroup r ℝ)) :
    realSpinSLCocycle r = steinbergPushoutCocycle hSt (realSpinSteinbergCoefficient r) := by
  have extFun {a b : CentralTwoCocycle SL (rootsOfUnity 2 ℝ)} (h : a.toFun = b.toFun) : a = b := by
    cases a
    cases b
    cases h
    rfl
  apply extFun
  funext xy
  let s := realSpinSection r
  let t := steinbergSection r
  change ρ (s.factorKernel xy.1 xy.2) = realSpinSteinbergCoefficient r (t.factorKernel xy.1 xy.2)
  apply (realSLSpinKernelEquiv (r + 1)).injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  change s xy.1 * s xy.2 * (s (xy.1 * xy.2))⁻¹ =
    (realSLSpinKernelEquiv (r + 1) (realSpinSteinbergCoefficient r (t.factorKernel xy.1 xy.2))).val
  change _ = (realSLSpinKernelEquiv (r + 1) ((ρ) _)).val
  rw [MulEquiv.apply_symm_apply]
  change realSpinSteinbergHom r (t xy.1) * realSpinSteinbergHom r (t xy.2) *
      (realSpinSteinbergHom r (t (xy.1 * xy.2)))⁻¹ =
    realSpinSteinbergHom r (t xy.1 * t xy.2 * (t (xy.1 * xy.2))⁻¹)
  simp only [map_mul, map_inv]

/-- The Kazhdan–Patterson real cocycle formed from the actual spin double cover. -/
noncomputable def realSpinKPCocycle (c : ℤ) : CentralTwoCocycle (GeneralLinear r ℝ) (rootsOfUnity 2 ℝ) :=
  realKPCocycle σ c

theorem realSpinKPCocycle_eq_pushout
    (hSt : (typeASteinbergProjection r ℝ).ker ≤ Subgroup.center (TypeASteinbergGroup r ℝ)) (c : ℤ) :
    realSpinKPCocycle r c =
      kpPullbackCocycle (steinbergPushoutCocycle hSt (realSpinSteinbergCoefficient r)) realQuadraticHilbertSymbol c :=
  congrArg (fun τ => realKPCocycle τ c) (realSpinSLCocycle_eq_pushout r hSt)

/-- The real Kazhdan–Patterson covering topology for the actual spin pullback. -/
@[instance_reducible]
noncomputable def realSpinKPTopology (c : ℤ) : TopologicalSpace (realSpinKPCocycle r c).Extension :=
  realKPTopology σ c (realSpinSLCocycleTopology r)

theorem realSpinKP_isTopologicalGroup (c : ℤ) :
    @IsTopologicalGroup (realSpinKPCocycle r c).Extension (realSpinKPTopology r c) _ :=
  realKP_isTopologicalGroup σ c (realSpinSLCocycleTopology r) (realSpinSLCocycle_isTopologicalGroup r)

theorem realSpinKP_isCoveringMap (c : ℤ) :
    @IsCoveringMap (realSpinKPCocycle r c).Extension (GeneralLinear r ℝ) (realSpinKPTopology r c) _
      (projection (realSpinKPCocycle r c)) :=
  realKP_isCoveringMap σ c (realSpinSLCocycleTopology r) (realSpinSLCocycle_isCoveringMap r)

/-- Every fibre of the actual real Kazhdan–Patterson cover has two elements. -/
theorem realSpinKP_card_fiber (c : ℤ) (g : GeneralLinear r ℝ) :
    Nat.card {x : (realSpinKPCocycle r c).Extension // projection (realSpinKPCocycle r c) x = g} = 2 :=
  card_realKP_projection_fiber σ c g

theorem realSpinKP_locallyCompactSpace (c : ℤ) :
    @LocallyCompactSpace (realSpinKPCocycle r c).Extension (realSpinKPTopology r c) :=
  realKP_locallyCompactSpace σ c (realSpinSLCocycleTopology r) (realSpinSLCocycle_isCoveringMap r)

theorem realSpinKP_t2Space (c : ℤ) :
    @T2Space (realSpinKPCocycle r c).Extension (realSpinKPTopology r c) :=
  realKP_t2Space σ c (realSpinSLCocycleTopology r) (realSpinSLCocycle_isCoveringMap r)

end Langlands.KazhdanPatterson
