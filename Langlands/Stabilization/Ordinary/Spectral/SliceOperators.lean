import Langlands.Stabilization.Ordinary.Spectral.CompactContractions

/-! Local character integrals for compact-equivariant slices of convolution kernels. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.FiniteVectors
open Langlands.TraceFormula.Ordinary Langlands.Archimedean
open scoped Classical CompactlySupported InnerProductSpace

namespace Langlands.Stabilization.Ordinary.Spectral.KernelRank

open private orbit includeTest include_apply from Langlands.Stabilization.Ordinary.Spectral.KernelRank
open private convolution left_conv from Langlands.Stabilization.Ordinary.Spectral.ProjectedTypes
open private restricted from Langlands.Stabilization.Ordinary.Spectral.CompactContractions

variable {H Y : Type} [Group H] [TopologicalSpace H] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (τ : UnitaryClass.{0,0} H) (dy : Measure Y) [IsFiniteMeasureOnCompacts dy] (t : C(Y, H))

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem continuous_orbit (x : τ.model.P.space) :
    Continuous fun y => UnitaryOrbit.action τ.model (t y) x :=
  (show Continuous (fun h => τ.model.act h x) from
    continuous_induced_rng.mpr (τ.model.continuous x.val)).comp t.continuous

private theorem integrable_orbit (a : C_c(Y, ℂ)) (x : τ.model.P.space) :
    Integrable (fun y => a y • UnitaryOrbit.action τ.model (t y) x) dy :=
  (a.continuous.smul (continuous_orbit τ t x)).integrable_of_hasCompactSupport
    a.hasCompactSupport.smul_right

/-- Integrate a local representation along a continuous parametrization, in
particular a translate of a height kernel. -/
def sliceOperator (a : C_c(Y, ℂ)) : τ.model.P.space →L[ℂ] τ.model.P.space := by
  let T : τ.model.P.space →ₗ[ℂ] τ.model.P.space :=
    { toFun := fun x => ∫ y, a y • UnitaryOrbit.action τ.model (t y) x ∂dy
      map_add' := fun x z => by
        simp only [map_add, smul_add]
        exact integral_add (integrable_orbit τ dy t a x) (integrable_orbit τ dy t a z)
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply, smul_comm (a _) c, integral_smul] }
  apply T.mkContinuous (∫ y, ‖a y‖ ∂dy)
  intro x
  have ha : Integrable (fun y => a y) dy :=
    a.continuous.integrable_of_hasCompactSupport a.hasCompactSupport
  rw [← integral_mul_const]
  change ‖∫ y, a y • UnitaryOrbit.action τ.model (t y) x ∂dy‖ ≤ _
  apply norm_integral_le_of_norm_le (ha.norm.mul_const ‖x‖)
  refine ae_of_all _ fun y => ?_
  rw [norm_smul]
  exact le_of_eq (congrArg (‖a y‖ * ·) (τ.model.isometry (t y) x.val))

theorem sliceOperator_apply (a : C_c(Y, ℂ)) (x : τ.model.P.space) :
    sliceOperator τ dy t a x = ∫ y, a y • UnitaryOrbit.action τ.model (t y) x ∂dy := rfl

/-- The finite diagonal gives an actual character on every test whose
integrated operator takes values in the indicated subspace. -/
theorem slice_trace (a : C_c(Y, ℂ)) (E : Submodule ℂ τ.model.P.space)
    [FiniteDimensional ℂ E] (h : ∀ x, sliceOperator τ dy t a x ∈ E) :
    let w := fun j => (stdOrthonormalBasis ℂ E j).val
    IsTraceClass (sliceOperator τ dy t a) ∧ operatorTrace (sliceOperator τ dy t a) =
      ∫ y, a y * ∑ j, ⟪w j,UnitaryOrbit.action τ.model (t y) (w j)⟫_ℂ ∂dy := by
  let e := stdOrthonormalBasis ℂ E
  let w := fun j => (e j).val
  let T := (sliceOperator τ dy t a).codRestrict E h
  have he := operatorTrace_finite_compression (M := ↥E) (H := ↥τ.model.P.space) E.subtypeL T
  refine ⟨he.1,he.2.trans ((operatorTrace_eq_sum_diagonal e _).trans ?_)⟩
  have hi (j) : Integrable
      (fun y => a y * ⟪w j,UnitaryOrbit.action τ.model (t y) (w j)⟫_ℂ) dy :=
    (a.continuous.mul (continuous_const.inner (continuous_orbit τ t (w j)))).integrable_of_hasCompactSupport
      a.hasCompactSupport.mul_right
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hi j]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪w j,sliceOperator τ dy t a (w j)⟫_ℂ = _
  rw [sliceOperator_apply, ← integral_inner (integrable_orbit τ dy t a (w j))]
  exact integral_congr_ae (ae_of_all _ fun y => inner_smul_right _ _ _)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    (dg : Measure G) [dg.IsHaarMeasure] {K : Subgroup G} {D : Type} [Group D]
    (i : D →* K) (j : D →* H) {p : Y → G} (hp : Topology.IsClosedEmbedding p)

/-- Restrict a compactly supported kernel to an embedded slice. -/
def restrictSlice (a : C_c(G, ℂ)) : C_c(Y, ℂ) :=
  ⟨⟨fun y => a (p y),a.continuous.comp hp.continuous⟩,a.hasCompactSupport.comp_isClosedEmbedding hp⟩

variable [Group Y] [IsTopologicalGroup Y] [Measure.IsMulLeftInvariant dy]

include hp in
/-- The slice and the local action transform by the same change of variables.
This suffices even if the slice does not pass through the identity. -/
theorem slice_image (f b c : C_c(G, ℂ)) (k : D → Y)
    (hs : ∀ d y, p (k d * y) = (i d).val * p y)
    (ht : ∀ d y, t (k d * y) = j d * t y) (x : τ.model.P.space) :
    sliceOperator τ dy t (restrictSlice hp (compactlySupportedMulConvolution dg
      (compactlySupportedMulConvolution dg f b) c)) x ∈
      localImage f i ((UnitaryOrbit.action τ.model).comp j) := by
  let R := ((convolution dg).flip c).comp (((convolution dg).flip b).comp (includeTest K f))
  let A : (orbit K f).toSubmodule →ₗ[ℂ] τ.model.P.space :=
    { toFun := fun u => sliceOperator τ dy t (restrictSlice hp (R u)) x
      map_add' := fun u v => by
        simp only [sliceOperator_apply, map_add, restrictSlice, CompactlySupportedContinuousMap.coe_mk,
          ContinuousMap.coe_mk, CompactlySupportedContinuousMap.add_apply, add_smul]
        exact integral_add (integrable_orbit τ dy t (restrictSlice hp (R u)) x)
          (integrable_orbit τ dy t (restrictSlice hp (R v)) x)
      map_smul' := fun a u => by
        simp only [sliceOperator_apply, map_smul, restrictSlice, CompactlySupportedContinuousMap.coe_mk,
          ContinuousMap.coe_mk, CompactlySupportedContinuousMap.smul_apply, RingHom.id_apply,
          smul_assoc, integral_smul] }
  let ρ := (UnitaryOrbit.action τ.model).comp j
  have he : ∀ d u, A (restricted f i d u) = linearRepresentation ρ d (A u) := by
    intro d u
    let g := includeTest K f u
    let h := includeTest K f (restricted f i d u)
    have hl (z : G) : h z = g ((i d).val⁻¹ * z) := by
      unfold h g
      rw [include_apply, include_apply]
      rfl
    let a := restrictSlice hp (R u)
    let a' := restrictSlice hp (R (restricted f i d u))
    have ha (y : Y) : a' (k d * y) = a y := by
      change convolution dg (convolution dg h b) c (p (k d * y)) =
        convolution dg (convolution dg g b) c (p y)
      rw [left_conv dg _ _ c (i d).val⁻¹ (left_conv dg g h b (i d).val⁻¹ hl), hs,
        inv_mul_cancel_left]
    change sliceOperator τ dy t a' x = UnitaryOrbit.action τ.model (j d) (sliceOperator τ dy t a x)
    rw [sliceOperator_apply, sliceOperator_apply,
      ← (UnitaryOrbit.action τ.model (j d)).integral_comp_comm (integrable_orbit τ dy t a x),
      ← integral_mul_left_eq_self (fun y => a' y • UnitaryOrbit.action τ.model (t y) x) (k d)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [ha, ht, map_mul, map_smul]
    rfl
  refine ⟨A.intertwiningMap_of_isIntertwiningMap (restricted f i) (linearRepresentation ρ) he,?_⟩
  let u : (orbit K f).toSubmodule := ⟨f,self_mem_orbitSpan _ _⟩
  change sliceOperator τ dy t
    (restrictSlice hp (convolution dg (convolution dg (includeTest K f u) b) c)) x = _
  rw [show includeTest K f u = f from CompactlySupportedContinuousMap.ext (include_apply K f u)]
  rfl

end Langlands.Stabilization.Ordinary.Spectral.KernelRank
