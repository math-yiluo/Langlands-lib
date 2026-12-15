import Langlands.Covering.KazhdanPatterson.KPArchRadialTransfer
import Langlands.Covering.KazhdanPatterson.KPArchTraceSigns
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceAdelicSplitting
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbitComparison
import Langlands.Covering.KazhdanPatterson.KPTraceCompatibleCentre
import Langlands.Global.SplitCoverLeftCosetProjection

/-! # The radial transfer on the complex local cover -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField BaseChange Covering.GenuineAutomorphic _root_.MeasureTheory
open NormalizedTwoCocycle.Extension (projection projection_surjective inl sectionMap
  range_inl_eq_ker_projection)
open scoped Classical Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction

section ComplexPlace
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ 2 c) {v : InfinitePlace K} (hv : v.IsComplex)
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "F" => placeCompletion K w
local notation "S" => C.datum.localCocycle w
local notation "E" => (S).Extension
local notation "G" => (Matrix (Fin 2) (Fin 2) ℂ)ˣ
local notation "q" => kpComplexPlaceLinearEquiv hv 2

/-- The projection from the local cover in complex coordinates. -/
def complexProjection : E →* G := (q).toMonoidHom.comp (projection S)

/-- Complex splitting with trivial coefficient coordinate. -/
def complexLift : G →* E :=
  (WeilHilbertSymbol.kpComplexPlaceSplitting hζ hv c C.hc C.ρ C.hJ C.s C.hs
    (kpComplexPlaceKernelCharacter K n hζ v 2 hv (C.hc w) (C.ρ w) _ (Or.inr rfl)
      (C.hcoeff w))).comp (q).symm.toMonoidHom

local notation "p" => complexProjection C hv
local notation "j" => complexLift C hv

theorem complexLift_right (b : G) : (j b).right = (q).symm b := rfl

theorem complexLift_proj (b : G) : p (j b) = b := (q).apply_symm_apply b

theorem complexProjection_ker : (p).ker = (projection S).ker := by
  ext e
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, complexProjection, MonoidHom.comp_apply]
  exact map_eq_one_iff (q).toMonoidHom (q).injective

theorem complexProjection_finite : ((p).ker : Set E).Finite := by
  rw [complexProjection_ker, ← range_inl_eq_ker_projection]
  exact Set.finite_range _

def complexLinearHomeomorph : GeneralLinear 2 F ≃ₜ G where
  toEquiv := (q).toEquiv
  continuous_toFun := by
    apply Units.continuous_map
    exact continuous_matrix fun i k =>
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).continuous.comp
        (continuous_apply k |>.comp (continuous_apply i))
  continuous_invFun := by
    apply Units.continuous_map
    exact continuous_matrix fun i k =>
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).symm.continuous.comp
        (continuous_apply k |>.comp (continuous_apply i))

theorem continuous_complexLift :
    letI := C.topology w
    Continuous j := by
  let := C.topology w
  let := C.group w
  exact continuous_lift_of_isLocalHomeomorph (C.proj w)
    (powerMapOpenAtOne_generalLinear 2 n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0))
    (S).ker_projection_le_center ((S).ker_projection_pow n (fun a => Subtype.ext a.property))
    (q).symm.toMonoidHom (complexLinearHomeomorph hv).symm.continuous j (complexLift_right C hv)

theorem complexProjection_local :
    letI := C.topology w
    IsLocalHomeomorph p := by
  let := C.topology w
  exact (complexLinearHomeomorph hv).isLocalHomeomorph.comp (C.proj w)

variable (x : GeneralLinear 2 K)
local notation "b₀" => q (baseChange K F 2 x)

/-- With trivial sign the star is the homomorphic lift of the power. -/
theorem complex_star_lift : kpTraceStarCoordinate C x w 1 = j ((b₀) ^ n) := by
  have hc : kpTraceDeterminantCorrection hζ c x w = 1 := by
    unfold kpTraceDeterminantCorrection
    simp [WeilHilbertSymbol.kpNumberFieldPlacePairing_of_isComplex hζ hv]
  have he : projection S (j (b₀)) = baseChange K F 2 x := (q).symm_apply_apply _
  rw [kpTraceStarCoordinate, hc, map_one, one_mul, one_mul, map_pow,
    pow_eq_kpNthPowerLift S (fun a : rootsOfUnity n K => show a ^ n = 1 from Subtype.ext a.property), he]
  rfl

theorem complex_star_conj (u : E) :
    u * kpTraceStarCoordinate C x w 1 * u⁻¹ = j (p u * (b₀) ^ n * (p u)⁻¹) := by
  have hk : u⁻¹ * j (p u) ∈ (p).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, complexLift_proj C hv, inv_mul_cancel]
  rw [complexProjection_ker C hv] at hk
  have h := Subgroup.mem_center_iff.mp ((S).ker_projection_le_center hk) (j ((b₀) ^ n))
  rw [complex_star_lift C hv, map_mul, map_mul, map_inv]
  apply mul_right_cancel (b := j (p u))
  rw [inv_mul_cancel_right, mul_assoc, mul_assoc u (j ((b₀) ^ n)), h, ← mul_assoc u,
    mul_inv_cancel_left]

end ComplexPlace

section Split
local notation "G" => (Matrix (Fin 2) (Fin 2) ℂ)ˣ
variable {E : Type*} [Group E] (p : E →* G) (j : G →* E) (hj : ∀ b, p (j b) = b)

/-- The kernel factor relative to a splitting. -/
def splitFactor (e : E) : p.ker :=
  ⟨e * (j (p e))⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hj, mul_inv_cancel]⟩

variable (χ : p.ker →* ℂ) (n : ℕ)

/-- Equivariant extension of the radial transfer through a splitting over complex matrices. -/
def complexTransfer (f : G → ℂ) (e : E) : ℂ :=
  χ (splitFactor p j hj e) * radialTransfer n f (p e)

theorem complexTransfer_lift (f : G → ℂ) (b : G) :
    complexTransfer p j hj χ n f (j b) = radialTransfer n f b := by
  have h : splitFactor p j hj (j b) = 1 := by
    apply Subtype.ext
    change j b * (j (p (j b)))⁻¹ = 1
    rw [hj, mul_inv_cancel]
  rw [complexTransfer, h, map_one, one_mul, hj]

theorem complexTransfer_mul (f : G → ℂ) (k : p.ker) (e : E) :
    complexTransfer p j hj χ n f (k.val * e) = χ k * complexTransfer p j hj χ n f e := by
  have hp : p (k.val * e) = p e := by rw [map_mul, k.property, one_mul]
  have h : splitFactor p j hj (k.val * e) = k * splitFactor p j hj e := by
    apply Subtype.ext
    change k.val * e * (j (p (k.val * e)))⁻¹ = k.val * (e * (j (p e))⁻¹)
    rw [hp, mul_assoc]
  rw [complexTransfer, h, map_mul, hp, mul_assoc, complexTransfer]

variable [TopologicalSpace E] [IsTopologicalGroup E] (hp : IsLocalHomeomorph p)
  (hk : (p.ker : Set E).Finite) (hn : 0 < n)

include hp hk hn in
theorem continuous_complexTransfer (hcj : Continuous j) {f : G → ℂ} (hf : Continuous f) :
    Continuous (complexTransfer p j hj χ n f) := by
  have := t2Space_of_group_local_homeomorph hp
  have : Finite p.ker := hk.to_subtype
  have hc : Continuous χ := continuous_of_discreteTopology
  have hcf : Continuous (splitFactor p j hj) :=
    (continuous_id.mul (hcj.comp hp.continuous).inv).subtype_mk _
  exact (hc.comp hcf).mul ((continuous_radialTransfer hn hf).comp hp.continuous)

include hp hk hn in
theorem hasCompactSupport_complexTransfer {f : G → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (complexTransfer p j hj χ n f) := by
  have := t2Space_of_group_local_homeomorph hp
  have hs : Function.Surjective p := fun b => ⟨_, hj b⟩
  have h := Global.isProperMap_groupHom_of_finiteKernel hp.continuous hp.isOpenMap hs hk
  apply HasCompactSupport.of_support_subset_isCompact
    (h.isCompact_preimage (hasCompactSupport_radialTransfer hn hf).isCompact)
  intro e he
  apply subset_tsupport
  intro hz
  exact he (by simp [complexTransfer, hz])

omit [TopologicalSpace E] [IsTopologicalGroup E] in
include hn in
theorem integral_triangle_complexTransfer (ν : Measure ℂ) [ν.IsAddHaarMeasure] {f : G → ℂ}
    (hf : ∀ (k l : Matrix.unitaryGroup (Fin 2) ℂ) b, f (Unitary.toUnits k * b * Unitary.toUnits l) = f b)
    (a b : ℂˣ) :
    (∫ z, complexTransfer p j hj χ n f (j (triangle (a ^ n) (b ^ n) z)) ∂ν) =
      ∫ z, f (triangle a b z) ∂ν := by
  simp only [complexTransfer_lift]
  exact integral_triangle_radialTransfer ν Complex.finrank_real_complex hn hf a b

end Split

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ 2 c) {v : InfinitePlace K} (hv : v.IsComplex)
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "G" => (Matrix (Fin 2) (Fin 2) ℂ)ˣ
local notation "p" => complexProjection C hv
local notation "j" => complexLift C hv

theorem complex_star_transfer (χ : (p).ker →* ℂ) (f : G → ℂ)
    (x : GeneralLinear 2 K) (u : (C.datum.localCocycle w).Extension) :
    complexTransfer p j (complexLift_proj C hv) χ n f (u * kpTraceStarCoordinate C x w 1 * u⁻¹) =
      radialTransfer n f (p u * kpComplexPlaceLinearEquiv hv 2
        (baseChange K (placeCompletion K w) 2 x) ^ n * (p u)⁻¹) := by
  rw [complex_star_conj C hv x u, complexTransfer_lift]

end Langlands.KazhdanPatterson.KPArchRadial
