import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.RingLayers
import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.AutomorphismFiltration
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.RadicalJacobian

/-! # Haar measure on the parabolic radical over a commutative multiplier ring

For a similitude model over a commutative multiplier ring `S` and a nonarchimedean local field
`k` acting on the matrix algebra through `S`, the Haar measure of the parabolic radical is
computed layer by layer in `k`-coordinates. The parabolic modulus of a standard Levi element
is the product over the layers of `|det_k Ad(x)|`. The displacement `u ↦ (α u)⁻¹ u` of a
continuous automorphism `α` that preserves the block-distance filtration and acts on layer
vectors through a `k`-linear map `Φ` scales Haar measure by the inverse of the product of
`|det_k(1 - Φ)|` over the layers. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Filter Topology
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

universe u v r

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel.{u, v} S n) (P : StandardLeviShape C.unitary)
  (k : Type*) [Field k] [Algebra k S] [Module k C.unitary.R] [IsScalarTower k S C.unitary.R]
  [FiniteDimensional k C.unitary.R]

/-! ### Linear maps of a layer in coordinates -/

/-- A `k`-linear endomorphism of the `r`-th skew-adjoint layer in the coordinates of its
basis. -/
def ringLayerMatrixMap (r : ℕ)
    (T : C.ringSkewLayerScalars P k r →ₗ[k] C.ringSkewLayerScalars P k r) :
    (Fin (C.ringLayerDim P k r) → k) →ₗ[k] (Fin (C.ringLayerDim P k r) → k) :=
  (C.ringLayerBasis P k r).equivFun.toLinearMap ∘ₗ T ∘ₗ
    (C.ringLayerBasis P k r).equivFun.symm.toLinearMap

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem det_ringLayerMatrixMap (r : ℕ)
    (T : C.ringSkewLayerScalars P k r →ₗ[k] C.ringSkewLayerScalars P k r) :
    LinearMap.det (C.ringLayerMatrixMap P k r T) = LinearMap.det T :=
  LinearMap.det_conj T (C.ringLayerBasis P k r).equivFun

/-- The coordinate form of an invertible endomorphism of a layer. -/
def ringLayerMatrixEquiv (r : ℕ)
    (T : C.ringSkewLayerScalars P k r →ₗ[k] C.ringSkewLayerScalars P k r)
    (hT : LinearMap.det T ≠ 0) :
    (Fin (C.ringLayerDim P k r) → k) ≃ₗ[k] (Fin (C.ringLayerDim P k r) → k) :=
  LinearMap.equivOfIsUnitDet (f := C.ringLayerMatrixMap P k r T)
    (isUnit_iff_ne_zero.mpr (by rwa [C.det_ringLayerMatrixMap]))

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem ringLayerMatrixEquiv_apply (r : ℕ)
    (T : C.ringSkewLayerScalars P k r →ₗ[k] C.ringSkewLayerScalars P k r)
    (hT : LinearMap.det T ≠ 0) (v : Fin (C.ringLayerDim P k r) → k) :
    C.ringLayerMatrixEquiv P k r T hT v =
      (C.ringLayerBasis P k r).equivFun (T ((C.ringLayerBasis P k r).equivFun.symm v)) := by
  rw [ringLayerMatrixEquiv, LinearMap.equivOfIsUnitDet_apply]
  rfl

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem det_ringLayerMatrixEquiv (r : ℕ)
    (T : C.ringSkewLayerScalars P k r →ₗ[k] C.ringSkewLayerScalars P k r)
    (hT : LinearMap.det T ≠ 0) :
    (LinearEquiv.det (C.ringLayerMatrixEquiv P k r T hT) : k) = LinearMap.det T := by
  rw [ringLayerMatrixEquiv, LinearEquiv.coe_det, LinearMap.coe_equivOfIsUnitDet,
    C.det_ringLayerMatrixMap]

/-- If the layer vector of `h` is the image of that of `g` under a `k`-linear map `Φ`
preserving the layer, the layer coordinates of `h` are those of `g` transformed by `Φ`. -/
theorem ringLayerCoord_eq_of_layerVector (r : ℕ) (Φ : C.unitary.R →ₗ[k] C.unitary.R)
    (hΦ : ∀ Y ∈ C.ringSkewLayerScalars P k r, Φ Y ∈ C.ringSkewLayerScalars P k r)
    (g h : C.ringRadicalFiltration P r)
    (hgh : C.ringLayerVector P r h = Φ (C.ringLayerVector P r g)) :
    C.ringLayerCoord P k r h = (C.ringLayerBasis P k r).equivFun
      (Φ.restrict hΦ ((C.ringLayerBasis P k r).equivFun.symm (C.ringLayerCoord P k r g))) := by
  unfold ringLayerCoord
  rw [LinearEquiv.symm_apply_apply]
  congr 1
  exact Subtype.ext hgh

/-! ### The adjoint action of the Levi on the layers -/

omit [IsTopologicalRing S] [T2Space S] [NeZero n] [FiniteDimensional k C.unitary.R] in
theorem ringConjLinear_mem_ringSkewLayer {x : C.G} (hx : x ∈ C.standardLevi P) (r : ℕ)
    {Y : C.unitary.R} (hY : Y ∈ C.ringSkewLayer P r) :
    C.ringConjLinear (C.matrixUnit x) Y ∈ C.ringSkewLayer P r :=
  ⟨C.ringConjLinear_mem_ringBlockSupport P (C.matrixUnit_mem_ringDiagBlocks P hx)
      (C.matrixUnit_inv_mem_ringDiagBlocks P hx) hY.1,
    C.mem_ringSkewSubmodule.mpr (by
      rw [C.adjoint_ringConjLinear, C.mem_ringSkewSubmodule.mp hY.2, map_neg])⟩

/-- Conjugation by a standard Levi element on the `r`-th skew-adjoint layer, over `k`. -/
def ringLayerConj (x : C.standardLevi P) (r : ℕ) :
    C.ringSkewLayerScalars P k r →ₗ[k] C.ringSkewLayerScalars P k r :=
  ((C.ringConjLinear (C.matrixUnit x.val)).restrictScalars k).restrict fun _ hY =>
    C.ringConjLinear_mem_ringSkewLayer P x.property r hY

omit [IsTopologicalRing S] [T2Space S] [NeZero n] [FiniteDimensional k C.unitary.R] in
theorem ringLayerConj_apply (x : C.standardLevi P) (r : ℕ) (Y : C.ringSkewLayerScalars P k r) :
    (C.ringLayerConj P k x r Y : C.unitary.R) = C.ringConjLinear (C.matrixUnit x.val) Y := rfl

omit [IsTopologicalRing S] [T2Space S] [NeZero n] [FiniteDimensional k C.unitary.R] in
theorem ringLayerConj_mul (x y : C.standardLevi P) (r : ℕ) :
    C.ringLayerConj P k (x * y) r = C.ringLayerConj P k x r ∘ₗ C.ringLayerConj P k y r := by
  apply LinearMap.ext
  intro Y
  apply Subtype.ext
  rw [LinearMap.comp_apply, C.ringLayerConj_apply, C.ringLayerConj_apply, C.ringLayerConj_apply,
    Subgroup.coe_mul, map_mul, C.ringConjLinear_mul, LinearMap.comp_apply]

omit [IsTopologicalRing S] [T2Space S] [NeZero n] [FiniteDimensional k C.unitary.R] in
theorem ringLayerConj_one (r : ℕ) : C.ringLayerConj P k 1 r = LinearMap.id := by
  apply LinearMap.ext
  intro Y
  apply Subtype.ext
  rw [C.ringLayerConj_apply, OneMemClass.coe_one, map_one, C.ringConjLinear_one,
    LinearMap.id_apply, LinearMap.id_apply]

omit [IsTopologicalRing S] [T2Space S] [NeZero n] [FiniteDimensional k C.unitary.R] in
theorem det_ringLayerConj_inv_mul_det (a : C.standardLevi P) (r : ℕ) :
    LinearMap.det (C.ringLayerConj P k a⁻¹ r) * LinearMap.det (C.ringLayerConj P k a r) = 1 := by
  rw [← LinearMap.det_comp, ← C.ringLayerConj_mul, inv_mul_cancel, C.ringLayerConj_one,
    LinearMap.det_id]

omit [IsTopologicalRing S] [T2Space S] [NeZero n] [FiniteDimensional k C.unitary.R] in
theorem det_ringLayerConj_ne_zero (x : C.standardLevi P) (r : ℕ) :
    LinearMap.det (C.ringLayerConj P k x r) ≠ 0 :=
  right_ne_zero_of_mul_eq_one (C.det_ringLayerConj_inv_mul_det P k x r)

/-- The layer coordinates of a conjugate by a standard Levi element. -/
theorem ringLayerCoord_normalizerConj (r : ℕ) (x : C.standardLevi P)
    (hx : x.val ∈ Subgroup.normalizer (C.ringRadicalFiltration P r : Set C.G))
    (g : C.ringRadicalFiltration P r) :
    C.ringLayerCoord P k r (HaarModulus.normalizerConj (C.ringRadicalFiltration P r) ⟨x.val, hx⟩ g) =
      (C.ringLayerBasis P k r).equivFun
        (C.ringLayerConj P k x r ((C.ringLayerBasis P k r).equivFun.symm
          (C.ringLayerCoord P k r g))) := by
  have hmem : x.val * g.val * x.val⁻¹ ∈ C.ringRadicalFiltration P r :=
    (Subgroup.mem_normalizer_iff.mp hx g.val).mp g.2
  have e : HaarModulus.normalizerConj (C.ringRadicalFiltration P r) ⟨x.val, hx⟩ g =
      ⟨x.val * g.val * x.val⁻¹, hmem⟩ :=
    Subtype.ext (HaarModulus.normalizerConj_apply _ _ _)
  rw [e]
  exact C.ringLayerCoord_eq_of_layerVector P k r _ _ g _ (C.ringLayerVector_conj P x.2 r g)

/-! ### The modulus -/

/-- The parabolic modulus is the Haar character of conjugation in the sense of
`HaarModulus.closedNormalizerCharacter`. -/
theorem ring_parabolicModulus_eq_closedNormalizerCharacter (m : C.standardLevi P) :
    C.parabolicModulus P m = (HaarModulus.closedNormalizerCharacter (C.parabolicRadical P)
      (C.isClosed_parabolicRadical P)
      ⟨m.val, C.mem_normalizer_parabolicRadical P m.property⟩ : ℝ≥0) := by
  have : LocallyCompactSpace (C.parabolicRadical P) :=
    (C.isClosed_parabolicRadical P).locallyCompactSpace
  rw [C.parabolicModulus_eq, HaarModulus.closedNormalizerCharacter_eq,
    HaarModulus.normalizerCharacter_apply]
  exact mulEquivHaarChar_congr_borel _ _ _

variable [TopologicalSpace k] [ValuativeRel k] [IsNonarchimedeanLocalField k]

/-- The product over the layers of `|det_k Ad(x)|`. -/
def ringLayerModulus (x : C.standardLevi P) : ℝ≥0 :=
  ∏ r ∈ Finset.range n, residueAbsoluteNNReal k (LinearMap.det (C.ringLayerConj P k x r))

variable [Invertible (2 : S)]

/-- The parabolic modulus of a standard Levi element is the product over the layers of the
absolute `k`-determinants of its adjoint action. -/
theorem ring_parabolicModulus_eq_layerModulus (y : Sˣ)
    (hy : Tendsto (fun j : ℕ => C.scalar ((y ^ j : Sˣ) : S)) atTop (𝓝 0))
    (hk : Continuous (algebraMap k S)) (x : C.standardLevi P) :
    C.parabolicModulus P x = C.ringLayerModulus P k x := by
  have hU := C.isClosed_parabolicRadical P
  have hcover : ∀ u : C.parabolicRadical P, ∃ K : OpenSubgroup (C.parabolicRadical P),
      IsCompact (K : Set (C.parabolicRadical P)) ∧ u ∈ K := by
    rw [← C.ringRadicalFiltration_zero P]
    exact C.ring_exists_isCompact_openSubgroup P y hy
  let L : ∀ r, (Fin (C.ringLayerDim P k r) → k) ≃ₗ[k] (Fin (C.ringLayerDim P k r) → k) :=
    fun r => C.ringLayerMatrixEquiv P k r (C.ringLayerConj P k x r)
      (C.det_ringLayerConj_ne_zero P k x r)
  have key : (HaarModulus.closedNormalizerCharacter (C.parabolicRadical P) hU
      ⟨x.val, C.mem_normalizer_parabolicRadical P x.property⟩ : ℝ≥0) =
      ∏ r ∈ Finset.range n, distribHaarChar k (LinearEquiv.det (L r)) := by
    refine HaarModulus.VectorFiltration.vectorFiltrationHaarModulus k (C.parabolicRadical P) hU
      hcover ⟨x.val, C.mem_normalizer_parabolicRadical P x.property⟩ n
      (C.ringRadicalFiltration P) (C.ringRadicalFiltration_zero P)
      (C.ringRadicalFiltration_eq_bot P)
      (fun r _ => C.ringRadicalFiltration_anti P (Nat.le_succ r))
      (fun r _ => C.mem_normalizer_ringRadicalFiltration P x.property r) (C.ringLayerDim P k)
      (C.ringLayerCoord P k) (fun r _ => C.ringLayerCoord_mul P k r)
      (fun r _ => C.ringLayerCoord_eq_zero_iff P k r)
      (fun r _ => C.continuous_ringLayerCoord P k hk r)
      (fun r _ => C.isOpenMap_ringLayerCoord P k hk r)
      (fun r _ => C.ringLayerCoord_surjective P k r) L ?_
    intro r _ g h hh
    have e : h = HaarModulus.normalizerConj (C.ringRadicalFiltration P r)
        ⟨x.val, C.mem_normalizer_ringRadicalFiltration P x.property r⟩ g := by
      apply Subtype.ext
      rw [HaarModulus.normalizerConj_apply]
      exact hh
    rw [e, C.ringLayerCoord_normalizerConj P k r x]
    exact (C.ringLayerMatrixEquiv_apply P k r (C.ringLayerConj P k x r)
      (C.det_ringLayerConj_ne_zero P k x r) _).symm
  rw [C.ring_parabolicModulus_eq_closedNormalizerCharacter, key, ringLayerModulus]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [distribHaarChar_eq_residueAbsoluteNNReal, C.det_ringLayerMatrixEquiv]

/-! ### Displacements of automorphisms preserving the filtration -/

attribute [local instance] HaarModulus.subgroupMeasurableSpace HaarModulus.subgroupBorelSpace

/-- **Haar scaling of a displacement on the parabolic radical.** Let `α` be a continuous
automorphism of the similitude group preserving every step of the block-distance filtration
and acting on layer vectors through a `k`-linear map `Φ` preserving the skew-adjoint layers.
If `1 - Φ` is invertible on every layer, the displacement `u ↦ (α u)⁻¹ u` on the first step
scales Haar measure by the inverse of the product over the layers of `|det_k(1 - Φ)|`. -/
theorem ring_map_twistedConjugationMap_of_layers (y : Sˣ)
    (hy : Tendsto (fun j : ℕ => C.scalar ((y ^ j : Sˣ) : S)) atTop (𝓝 0))
    (hk : Continuous (algebraMap k S)) (α : C.G ≃ₜ* C.G)
    (hα : ∀ r ≤ n, ∀ g : C.G,
      α g ∈ C.ringRadicalFiltration P r ↔ g ∈ C.ringRadicalFiltration P r)
    (Φ : C.unitary.R →ₗ[k] C.unitary.R)
    (hΦ : ∀ r, ∀ Y ∈ C.ringSkewLayerScalars P k r, Φ Y ∈ C.ringSkewLayerScalars P k r)
    (hαΦ : ∀ r < n, ∀ g : C.G, g ∈ C.ringRadicalFiltration P r →
      C.ringLayerVector P r (α g) = Φ (C.ringLayerVector P r g))
    (hT : ∀ r, LinearMap.det (LinearMap.id - Φ.restrict (hΦ r)) ≠ 0)
    [mH : MeasurableSpace (C.ringRadicalFiltration P 0)]
    [hBH : BorelSpace (C.ringRadicalFiltration P 0)]
    (μ : Measure (C.ringRadicalFiltration P 0)) [μ.IsHaarMeasure] :
    μ.map (QuotientIntegration.twistedConjugationMap
        (QuotientIntegration.subgroupAutomorphism _ α (hα 0 (Nat.zero_le n)))) =
      ((∏ r ∈ Finset.range n, residueAbsoluteNNReal k
        (LinearMap.det (LinearMap.id - Φ.restrict (hΦ r))))⁻¹ : ℝ≥0) • μ := by
  obtain rfl : mH = borel _ := hBH.measurable_eq
  have hcl : IsClosed (C.ringRadicalFiltration P 0 : Set C.G) := by
    rw [C.ringRadicalFiltration_zero P]
    exact C.isClosed_parabolicRadical P
  let D : ∀ r, (Fin (C.ringLayerDim P k r) → k) ≃ₗ[k] (Fin (C.ringLayerDim P k r) → k) :=
    fun r => C.ringLayerMatrixEquiv P k r (LinearMap.id - Φ.restrict (hΦ r)) (hT r)
  have hD (r : ℕ) (v : Fin (C.ringLayerDim P k r) → k) : D r v = (C.ringLayerBasis P k r).equivFun
      ((LinearMap.id - Φ.restrict (hΦ r) :
        C.ringSkewLayerScalars P k r →ₗ[k] C.ringSkewLayerScalars P k r)
        ((C.ringLayerBasis P k r).equivFun.symm v)) :=
    C.ringLayerMatrixEquiv_apply P k r _ (hT r) v
  have hdet (r : ℕ) : (LinearEquiv.det (D r) : k) =
      LinearMap.det (LinearMap.id - Φ.restrict (hΦ r)) :=
    C.det_ringLayerMatrixEquiv P k r _ (hT r)
  have key := HaarModulus.VectorFiltration.map_twistedConjugationMap_of_automorphismFiltration
    (k := k) n (C.ringRadicalFiltration P) hcl (C.ringRadicalFiltration_eq_bot P)
    (C.ring_exists_isCompact_openSubgroup P y hy)
    (fun r _ => C.ringRadicalFiltration_anti P (Nat.le_succ r)) α hα
    (C.ringLayerDim P k) (C.ringLayerCoord P k) (fun r _ => C.ringLayerCoord_mul P k r)
    (fun r _ => C.ringLayerCoord_eq_zero_iff P k r)
    (fun r _ => C.continuous_ringLayerCoord P k hk r)
    (fun r _ => C.isOpenMap_ringLayerCoord P k hk r)
    (fun r _ => C.ringLayerCoord_surjective P k r) D
    (fun r hr g => by
      rw [C.ringLayerCoord_eq_of_layerVector P k r Φ (hΦ r) g
          (QuotientIntegration.subgroupAutomorphism _ α (hα r hr.le) g)
          (hαΦ r hr g.val g.property), hD, LinearMap.sub_apply, LinearMap.id_apply,
        map_sub, LinearEquiv.apply_symm_apply])
    μ
  rw [key]
  have hfac : HaarModulus.VectorFiltration.displacementFiltrationFactor D 0 n =
      (((∏ r ∈ Finset.range n, residueAbsoluteNNReal k
        (LinearMap.det (LinearMap.id - Φ.restrict (hΦ r))))⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [← Finset.prod_inv_distrib, ENNReal.ofNNReal_finsetProd,
      HaarModulus.VectorFiltration.displacementFiltrationFactor, ← Finset.range_eq_Ico]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [distribHaarChar_eq_residueAbsoluteNNReal, hdet r, ENNReal.coe_inv]
    exact (map_ne_zero _).mpr (hT r)
  rw [hfac]
  exact (ENNReal.smul_def _ _).symm

end SimilitudeModel

end Langlands.BaseChange.Unitary
