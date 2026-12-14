import Langlands.Shimura.PEL.HarrisKottwitzCotangentReduction
import Langlands.Shimura.PEL.HarrisKottwitzPeriodFrobenius

/-! # The tangent quotient of the dual Dieudonné lattice -/

noncomputable section
open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF'
set_option maxHeartbeats 800000
set_option quotPrecheck false

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    (M : DieudonneModule p k)
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "ρ" => WittVector.constantCoeff (p := p) (R := k)
local notation "j" => algebraMap W L
local notation "S" => Module.Dual L M.RationalSpace
private local instance : RingHomSurjective (WittVector.frobeniusEquiv p k).toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).surjective⟩
local notation "q" => (LinearMap.range M.F).mkQ

/-- The dual of the image of integral Frobenius. -/
def upperDual : Submodule W S where
  carrier := {x | ∀ z, x (1 ⊗ₜ[W] M.F z) ∈ (j).range}
  zero_mem' := fun _ => (j).range.zero_mem
  add_mem' hx hy := fun z => (j).range.add_mem (hx z) (hy z)
  smul_mem' a x hx z := by
    change (a • x) (1 ⊗ₜ[W] M.F z) ∈ (j).range
    rw [← algebraMap_smul L, LinearMap.smul_apply, smul_eq_mul]
    exact (j).range.mul_mem ⟨_,rfl⟩ (hx z)

theorem dualF_mem_upper (x : S) : dualF (crystalF M) x ∈ upperDual M ↔
    ∀ z : M.X, x (1 ⊗ₜ[W] z) ∈ (j).range := by
  change (∀ z, dualF (crystalF M) x (1 ⊗ₜ[W] M.F z) ∈ (j).range) ↔ _
  refine forall_congr' fun z => ?_
  have he : crystalF M (1 ⊗ₜ[W] z) = 1 ⊗ₜ[W] M.F z := by
    change M.rationalFrobenius _ = _
    rw [M.rationalFrobenius_tmul, map_one]
  rw [← he, dualF_eval, sigma_integral]

theorem exists_upperLift (x : upperDual M) :
    ∃ l : Module.Dual W M.X, ∀ z, (j) (l z) = (p : L) * x.val (1 ⊗ₜ[W] z) := by
  have hx (z : M.X) : ((p : L) • x.val) (1 ⊗ₜ[W] z) ∈ (j).range := by
    have h := x.property (M.V z)
    rw [M.FV, TensorProduct.tmul_smul, ← algebraMap_smul L, map_natCast, map_smul] at h
    exact h
  obtain ⟨l,hl⟩ := (dual_baseChange_iff L _).mpr hx
  refine ⟨l, fun z => ?_⟩
  have h := DFunLike.congr_fun hl (1 ⊗ₜ[W] z)
  change l z • (1 : L) = _ at h
  rw [Algebra.smul_def, mul_one] at h
  exact h

/-- The integral restriction of `p x` for `x` dual to the Frobenius image. -/
def upperLift (x : upperDual M) : Module.Dual W M.X := (exists_upperLift M x).choose

theorem upperLift_spec (x : upperDual M) (z : M.X) :
    (j) (upperLift M x z) = (p : L) * x.val (1 ⊗ₜ[W] z) :=
  (exists_upperLift M x).choose_spec z

theorem upperLift_dvd (x : upperDual M) (z : M.X) :
    (p : W) ∣ upperLift M x z ↔ x.val (1 ⊗ₜ[W] z) ∈ (j).range := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a, mul_left_cancel₀ (WittVector.FractionRing.p_nonzero p k) ?_⟩
    rw [← upperLift_spec, ha, map_mul, map_natCast]
  · rintro ⟨a,ha⟩
    refine ⟨a, IsFractionRing.injective W L ?_⟩
    rw [upperLift_spec, map_mul, map_natCast, ha]

theorem upperLift_vanishes (x : upperDual M) (z : M.X) : (ρ) (upperLift M x (M.F z)) = 0 := by
  rw [← RingHom.mem_ker, WittVector.ker_constantCoeff, Ideal.mem_span_singleton, upperLift_dvd]
  exact x.property z

/-- The residue of `p x` on the Frobenius quotient. -/
def boundary : upperDual M →ₛₗ[ρ] Module.Dual k M.FrobeniusQuotient where
  toFun x := cotangentReduction M (upperLift M x) (upperLift_vanishes M x)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    obtain ⟨z,rfl⟩ := (LinearMap.range M.F).mkQ_surjective z
    change (ρ) (upperLift M (x + y) z) = (ρ) (upperLift M x z) + (ρ) (upperLift M y z)
    rw [← map_add]
    apply congrArg (ρ)
    apply IsFractionRing.injective W L
    rw [map_add, upperLift_spec, upperLift_spec, upperLift_spec, Submodule.coe_add,
      LinearMap.add_apply, mul_add]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    obtain ⟨z,rfl⟩ := (LinearMap.range M.F).mkQ_surjective z
    change (ρ) (upperLift M (a • x) z) = (ρ) a * (ρ) (upperLift M x z)
    rw [← map_mul]
    apply congrArg (ρ)
    apply IsFractionRing.injective W L
    rw [map_mul, upperLift_spec, upperLift_spec, Submodule.coe_smul,
      ← algebraMap_smul L, LinearMap.smul_apply, smul_eq_mul, mul_left_comm]

theorem boundary_apply (x : upperDual M) (z : M.X) :
    boundary M x ((q) z) = (ρ) (upperLift M x z) := rfl

theorem boundary_eq_zero_iff (x : upperDual M) :
    boundary M x = 0 ↔ ∀ z : M.X, x.val (1 ⊗ₜ[W] z) ∈ (j).range := by
  change cotangentReduction M (upperLift M x) (upperLift_vanishes M x) = 0 ↔ _
  rw [cotangentReduction_eq_zero_iff]
  exact forall_congr' (upperLift_dvd M x)

theorem boundary_surjective : Function.Surjective (boundary M) := by
  intro f
  obtain ⟨l,hl,rfl⟩ := cotangentReduction_surjective M f
  let x : S := (p : L)⁻¹ • Module.Dual.baseChange L l
  have he (z : M.X) : (p : L) * x (1 ⊗ₜ[W] z) = (j) (l z) := by
    change (p : L) * ((p : L)⁻¹ * (l z • (1 : L))) = _
    rw [mul_inv_cancel_left₀ (WittVector.FractionRing.p_nonzero p k), Algebra.smul_def, mul_one]
  have hx : x ∈ upperDual M := by
    intro z
    have hz := hl z
    rw [← RingHom.mem_ker, WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hz
    obtain ⟨a,ha⟩ := hz
    refine ⟨a,mul_left_cancel₀ (WittVector.FractionRing.p_nonzero p k) ?_⟩
    rw [he,ha,map_mul,map_natCast]
  refine ⟨⟨x,hx⟩, ?_⟩
  apply LinearMap.ext
  intro z
  obtain ⟨z,rfl⟩ := (LinearMap.range M.F).mkQ_surjective z
  rw [boundary_apply, cotangentReduction_apply]
  apply congrArg (ρ)
  apply IsFractionRing.injective W L
  rw [upperLift_spec]
  exact he z

theorem boundary_comp (x y : upperDual M) (a : M.X →ₗ[W] M.X)
    (a₀ : M.FrobeniusQuotient →ₗ[k] M.FrobeniusQuotient)
    (ha : ∀ z, (q) (a z) = a₀ ((q) z))
    (hy : ∀ z : M.X, y.val (1 ⊗ₜ[W] z) = x.val (1 ⊗ₜ[W] a z)) :
    boundary M y = (boundary M x).comp a₀ := by
  apply LinearMap.ext
  intro z
  obtain ⟨z,rfl⟩ := (LinearMap.range M.F).mkQ_surjective z
  rw [LinearMap.comp_apply, ← ha, boundary_apply, boundary_apply]
  apply congrArg (ρ)
  apply IsFractionRing.injective W L
  rw [upperLift_spec, upperLift_spec, hy]

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
