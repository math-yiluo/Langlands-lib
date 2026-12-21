import Langlands.Covering.KazhdanPatterson.KPArchSmoothHalfTransfer
import Langlands.Covering.KazhdanPatterson.KPArchMatchingTest
import Langlands.GroupTheory.NilpotentPowerSection

/-! # Smooth local weights for the archimedean covering groups -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical ContDiff Manifold Matrix.Norms.Operator Topology
open Filter Set
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField WeilHilbertSymbol BaseChange
open NormalizedTwoCocycle.Extension (projection inl range_inl_eq_ker_projection)
attribute [local instance] trivialCoefficientAction
open private inverseCharacter from Langlands.Covering.KazhdanPatterson.KPArchMatchingTest

/-- A smooth expression in the projected matrix near every point of the cover. -/
def LocalSmoothWeight {𝕜 E : Type*} [RCLike 𝕜] [TopologicalSpace E]
    (p : E → GeneralLinear 2 𝕜) (w : E → ℂ) : Prop :=
  ∀ e, ∃ F : GeneralLinear 2 𝕜 → ℂ,
    ContMDiffAt 𝓘(ℝ, Matrix (Fin 2) (Fin 2) 𝕜) 𝓘(ℝ, ℂ) ∞ F (p e) ∧
      ∀ᶠ x in 𝓝 e, w x = F (p x)

section Real
variable {K : Type} [Field K] [NumberField K] {hζ : (primitiveRoots 2 K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ 2 c) {v : InfinitePlace K} (hv : v.IsReal)
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "S" => C.datum.localCocycle w
local notation "E" => (S).Extension
local notation "G" => GeneralLinear 2 ℝ
local notation "H" => WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w
local notation "p" => realProjection C hv
local notation "χ" => inverseCharacter C p (realProjection_ker C hv)

/-- The kernel element given by the real Hilbert symbol of minus one with itself. -/
def realMinusSquare : (p).ker :=
  ⟨inl S (H (-1) (-1)), by
    rw [realProjection_ker, ← range_inl_eq_ker_projection]
    exact ⟨_, rfl⟩⟩

theorem realProjection_central : (p).ker ≤ Subgroup.center E := by
  rw [realProjection_ker]
  exact (S).ker_projection_le_center

theorem realMinusSquare_eq (z : E) (hz : p z = -1) : (realMinusSquare C hv).val = z ^ 2 := by
  change inl S (H (-1) (-1)) = _
  rw [← C.diagonalSection_neg_neg]
  apply Langlands.pow_eq_of_map_eq_of_central_kernel 2 p (realProjection_central C hv)
  · rw [realProjection_ker]
    exact (S).ker_projection_pow 2 (fun a => Subtype.ext a.property)
  · exact (realProjection_neg C hv).trans hz.symm

theorem realMinusSquare_character : χ (realMinusSquare C hv) = -1 := by
  let a := H (-1) (-1)
  have ha : a ≠ 1 := by
    have h : realPlaceRootsEquiv hζ hv a = realQuadraticNegOne := by
      unfold a
      rw [realPlaceRootsEquiv_kpNumberFieldPlacePairing, realQuadraticHilbertSymbol_apply]
      simp
    intro he
    rw [he, map_one] at h
    exact (show (1 : ℝ) ≠ -1 by norm_num) (congrArg (fun z : rootsOfUnity 2 ℝ => (z.val : ℝ)) h)
  have hs : a ^ 2 = 1 := Subtype.ext a.property
  have hsq : (C.ε.val a : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, ← map_pow, hs, map_one, Units.val_one]
  have hneg : (C.ε.val a : ℂ) = -1 := by
    refine (sq_eq_one_iff.mp hsq).resolve_left fun h => ha (C.ε.property ?_)
    rw [map_one]
    exact Units.ext h
  change ((C.ε.val a)⁻¹ : ℂˣ).val = -1
  rw [Units.val_inv_eq_inv_val, hneg, inv_neg, inv_one]

theorem smooth_realWeight :
    letI := C.topology w
    ∀ σ : PolarSection p, LocalSmoothWeight p (σ.transfer χ (fun _ : G => 1)) := by
  let := C.topology w
  let := C.group w
  intro σ
  exact σ.smooth_transfer contMDiff_const (fun _ _ _ => rfl) χ (realProjection_covering C hv)
    (realProjection_central C hv) (fun z hz => ⟨realMinusSquare C hv, realMinusSquare_eq C hv z hz,
      realMinusSquare_character C hv⟩)
end Real

section Complex
local notation "G" => GeneralLinear 2 ℂ
variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem smooth_complexWeight (p : E →* G) (j : G →* E) (hj : ∀ b, p (j b) = b)
    (χ : p.ker →* ℂ) {n : ℕ} (hp : IsLocalHomeomorph p) (hk : (p.ker : Set E).Finite)
    (hn : 0 < n) (hcj : Continuous j) :
    LocalSmoothWeight p (complexTransfer p j hj χ n (fun _ => 1)) := by
  have := t2Space_of_group_local_homeomorph hp
  have : Finite p.ker := hk.to_subtype
  have hcf : Continuous (splitFactor p j hj) :=
    (continuous_id.mul (hcj.comp hp.continuous).inv).subtype_mk _
  have hs := smooth_radialTransfer (𝕜 := ℂ) hn (f := fun _ => 1) contMDiff_const (fun _ _ _ => rfl)
  intro e
  refine ⟨fun g => χ (splitFactor p j hj e) * radialTransfer n (fun _ => 1) g,
    ((contDiffAt_const (c := χ (splitFactor p j hj e))).mul contDiffAt_id).contMDiffAt.comp
      (p e) (hs _), ?_⟩
  have he : ∀ᶠ y in 𝓝 e, splitFactor p j hj y = splitFactor p j hj e :=
    hcf.continuousAt.eventually (show ∀ᶠ k in 𝓝 (splitFactor p j hj e), k = splitFactor p j hj e
      by simp [nhds_discrete])
  filter_upwards [he] with x hx
  rw [complexTransfer, hx]

end Complex
end Langlands.KazhdanPatterson.KPArchRadial
