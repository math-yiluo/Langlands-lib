import Langlands.Shimura.PEL.HarrisKottwitzBoundaryGenerators
import Langlands.Shimura.PEL.HarrisKottwitzTangentPair
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # The tangent space in the reduction of the polarized Dieudonné dual -/
noncomputable section
open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF'
set_option maxHeartbeats 800000
set_option quotPrecheck false

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    (M : DieudonneModule p k) {I : Type} [Fintype I] [DecidableEq I]
    (b : Module.Basis I (WittVector p k) M.X)
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "ρ" => WittVector.constantCoeff (p := p) (R := k)
local notation "N" => Module.Dual W M.X
local notation "T" => Module.Dual k M.FrobeniusQuotient
variable (h : Module.Dual (WittVector p k) M.X ≃ₗ[(WittVector p k)] M.X)

/-- Coefficients of an integral functional in the dual basis, reduced modulo the prime. -/
def dualReduction (x : N) : I → k := fun i => (ρ) (x (b i))

omit [Fintype I] [DecidableEq I] in
theorem dualReduction_surjective : Function.Surjective (dualReduction M b) := by
  intro x
  choose a ha using fun i => WittVector.constantCoeff_surjective p (x i)
  refine ⟨b.constr W a, ?_⟩
  ext i
  rw [dualReduction, Module.Basis.constr_basis, ha]

/-- Reduction of the integral pairing in the given coordinates. -/
def boundaryForm : LinearMap.BilinForm k (I → k) :=
  Matrix.toBilin' (Matrix.of fun i j => (ρ) (b.dualBasis i (h (b.dualBasis j))))

theorem boundaryForm_apply (x y : N) :
    boundaryForm M b h (dualReduction M b x) (dualReduction M b y) = (ρ) (x (h y)) := by
  rw [boundaryForm, Matrix.toBilin'_apply]
  conv_rhs => rw [← b.dualBasis.sum_repr x, ← b.dualBasis.sum_repr y]
  simp only [Matrix.of_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.dualBasis_repr,
    map_sum, map_smul, smul_eq_mul, map_mul, Finset.mul_sum, dualReduction]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem boundaryForm_injective : Function.Injective (boundaryForm M b h) := by
  intro x y he
  obtain ⟨u,rfl⟩ := dualReduction_surjective M b x
  obtain ⟨v,rfl⟩ := dualReduction_surjective M b y
  funext i
  have ht := DFunLike.congr_fun he (dualReduction M b (h.symm (b i)))
  rw [boundaryForm_apply, boundaryForm_apply, h.apply_symm_apply] at ht
  exact ht

/-- The reduced pairing remains perfect. -/
def boundaryDuality : (I → k) ≃ₗ[k] Module.Dual k (I → k) :=
  LinearEquiv.ofInjectiveOfFinrankEq (boundaryForm M b h) (boundaryForm_injective M b h)
    Subspace.dual_finrank_eq.symm

theorem boundaryDuality_apply (x y : N) :
    boundaryDuality M b h (dualReduction M b x) (dualReduction M b y) = (ρ) (x (h y)) :=
  boundaryForm_apply M b h x y

variable (H : Module.Dual (FractionRing (WittVector p k)) M.RationalSpace →ₗ[FractionRing (WittVector p k)]
    M.RationalSpace)
  (hh : ∀ l : Module.Dual (WittVector p k) M.X,
    H (Module.Dual.baseChange (FractionRing (WittVector p k)) l) = 1 ⊗ₜ[WittVector p k] h l)
  (hF : ∀ l : Module.Dual (FractionRing (WittVector p k)) M.RationalSpace,
    crystalF M (H l) = (p : FractionRing (WittVector p k)) • H (dualF (crystalF M) l))

theorem upperLift_baseChange (x : upperDual M) :
    Module.Dual.baseChange L (upperLift M x) = (p : L) • x.val := by
  apply (TensorProduct.isBaseChange W _ L).algHom_ext
  intro z
  change upperLift M x z • (1 : L) = (p : L) * x.val (1 ⊗ₜ[W] z)
  rw [Algebra.smul_def, mul_one, upperLift_spec]

include hh hF in
include b in
omit [Fintype I] [DecidableEq I] in
theorem upperLift_image (x : upperDual M) : ∃ t, h (upperLift M x) = M.F t := by
  obtain ⟨y,hy⟩ := (dualF_bijective (crystalF M)).surjective x.val
  have hin := (dualF_mem_upper M y).mp (hy.symm ▸ x.property)
  obtain ⟨l,hl⟩ := (dual_baseChange_iff L y).mpr hin
  refine ⟨h l, ?_⟩
  have he : (1 : L) ⊗ₜ[W] h (upperLift M x) = (1 : L) ⊗ₜ[W] M.F (h l) := by
    rw [← hh, upperLift_baseChange, map_smul, ← hy, ← hF, ← hl, hh]
    change M.rationalFrobenius _ = _
    rw [M.rationalFrobenius_tmul, map_one]
  apply b.repr.injective
  ext i : 1
  apply IsFractionRing.injective W L
  have hc := congrArg (fun z => (b.baseChange L).repr z i) he
  simpa only [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one] using hc

include hh hF in
theorem boundary_isotropic (x y : T) :
    boundaryDuality M b h (boundaryCoordinates M b x) (boundaryCoordinates M b y) = 0 := by
  obtain ⟨u,rfl⟩ := boundary_surjective M x
  obtain ⟨v,rfl⟩ := boundary_surjective M y
  change boundaryDuality M b h (dualReduction M b (upperLift M u))
    (dualReduction M b (upperLift M v)) = 0
  obtain ⟨t,ht⟩ := upperLift_image M b h H hh hF v
  rw [boundaryDuality_apply, ht, upperLift_vanishes]

/-- The tangent inclusion for a frame compatible with Frobenius and of the indicated dimension. -/
def boundaryTangentPair (hd : Fintype.card I = 2 * Module.finrank k T) :
    TangentPair k (I → k) T where
  incl := boundaryCoordinates M b
  inj := boundaryCoordinates_injective M b
  pairing := boundaryDuality M b h
  isotropic := boundary_isotropic M b h H hh hF
  dimension := by rw [Module.finrank_pi, hd]

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
