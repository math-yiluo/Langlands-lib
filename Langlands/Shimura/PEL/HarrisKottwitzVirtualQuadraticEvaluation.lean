import Langlands.Shimura.PEL.HarrisKottwitzVirtualEvaluationDeterminant
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-! # Evaluations on the two integral eigenspaces -/
noncomputable section
open Module NumberField
open scoped TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
namespace CrystalPeriod
open private WittQuadratic.generates from Langlands.Shimura.PEL.HarrisKottwitzVirtualWittEmbedding

variable {M J L : Type} [Field M] [CharZero M] [Field J] [CharZero J]
    [Field L] [NumberField L] [Algebra.IsQuadraticExtension ℚ L] [Algebra L M]
    (alg : Algebra ℚ M) {I : Type} [Fintype I] [DecidableEq I] (b : Basis I L M)
    {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {τ : L →+* ℂ} {C : WittClosure p k} {θ : ℂ →+* PadicAlgCl p} (Q : WittQuadratic C θ τ)
    (ι : J →+* FractionRing (WittVector p k))
    {X : Type} [AddCommGroup X] [Module (WittVector p k) X] (f : End (WittVector p k) X)
local notation "T" => J ⊗[ℚ] M
local notation "W" => WittVector p k
local notation "F" => FractionRing (WittVector p k)
local notation "ρ" => algebraMap W F
private local instance : CharZero F := charZero_of_injective_ringHom
  (DieudonneModule.padicToWittFraction p k).injective

/-- An additive family of functionals separating lattice vectors, compatible
with the coefficient field and the action of the quadratic generator. -/
structure QuadraticEvaluation where
  form : (T) →+ X →ₗ[W] F
  left : ∀ a m y, form (a ⊗ₜ[ℚ] m) y = ι a * form (1 ⊗ₜ[ℚ] m) y
  generator : ∀ m y, form (1 ⊗ₜ[ℚ] ((Q.x : L) • m)) y = form (1 ⊗ₜ[ℚ] m) (f y)
  separates : ∀ y, (∀ m, form (1 ⊗ₜ[ℚ] m) y = 0) → y = 0

namespace QuadraticEvaluation
variable {alg Q ι f} (D : QuadraticEvaluation alg Q ι f)
    {a : WittVector p k} (α : L →+* FractionRing (WittVector p k))
    (ha : α Q.x = algebraMap (WittVector p k) (FractionRing (WittVector p k)) a)

/-- Restrict to an integral eigenspace. -/
def restrict (a : W) : (T) →+ (f.eigenspace a) →ₗ[W] F where
  toFun z := (D.form z).domRestrict _
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

omit [CharZero M] [PerfectRing k p] in
include ha in
theorem scalar (y : f.eigenspace a) (r : J) (c : L) (m : M) :
    D.restrict a (r ⊗ₜ[ℚ] (c • m)) y = ι r * α c * D.restrict a (1 ⊗ₜ[ℚ] m) y := by
  have htop : Algebra.adjoin ℚ ({(Q.x : L)} : Set L) = ⊤ :=
    WittQuadratic.generates Q _ (Algebra.self_mem_adjoin_singleton _ _)
  have hc : c ∈ Algebra.adjoin ℚ ({(Q.x : L)} : Set L) := by rw [htop]; trivial
  change D.form _ y.val = _ * D.form _ y.val
  rw [D.left, mul_assoc]
  congr 1
  induction hc using Algebra.adjoin_induction generalizing m with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    rw [D.generator, End.mem_eigenspace_iff.mp y.property, map_smul, ha, Algebra.smul_def]
  | algebraMap q =>
    let : IsScalarTower ℚ L M := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    rw [IsScalarTower.algebraMap_smul, ← TensorProduct.smul_tmul, D.left]
    simp [Algebra.smul_def]
  | add x z _ _ hx hz =>
    rw [add_smul, TensorProduct.tmul_add, map_add, LinearMap.add_apply, hx, hz, map_add, add_mul]
  | mul x z _ _ hx hz => rw [mul_smul, hx, hz, map_mul, mul_assoc]

/-- Coordinates obtained by evaluating the field basis on a vector. -/
def coords (a : W) : (f.eigenspace a) →ₗ[W] (I → F) :=
  LinearMap.pi fun i => D.restrict a (1 ⊗ₜ[ℚ] b i)

omit [DecidableEq I] [CharZero M] [PerfectRing k p] in
include D ha b in
theorem coords_injective : Function.Injective (D.coords b a) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro y hy
  apply Subtype.ext
  apply D.separates
  intro m
  rw [← b.sum_repr m, TensorProduct.tmul_sum, map_sum, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  change D.restrict a _ y = 0
  rw [D.scalar α ha]
  have h : D.restrict a (1 ⊗ₜ[ℚ] b i) y = 0 := congrFun hy i
  rw [h, mul_zero]

omit [DecidableEq I] [CharZero M] [PerfectRing k p] in
include ha in
theorem independent {N : Type} (u : Basis N W (f.eigenspace a)) :
    LinearIndependent F (D.coords b a ∘ u) := by
  rw [← LinearIndependent.iff_fractionRing W F]
  exact u.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (D.coords_injective b α ha))

omit [CharZero M] [PerfectRing k p] in
include ha in
theorem det_ne_zero (u : Basis I W (f.eigenspace a)) :
    (evalMatrix alg b (onBasis alg u (D.restrict a)) 1).det ≠ 0 := by
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff]
  convert D.independent b α ha u using 1
  ext j i
  simp only [Matrix.col, evalMatrix, one_mul]
  rfl

variable [Module.Finite (WittVector p k) X] [Module.Free (WittVector p k) X]
omit [DecidableEq I] [CharZero M] in
include D ha b in
theorem rank_le : finrank W (f.eigenspace a) ≤ Fintype.card I := by
  have h := (D.independent b α ha (Module.finBasis W (f.eigenspace a))).fintype_card_le_finrank
  simpa using h

variable [IsCMField L]
omit [DecidableEq I] [CharZero M] in
include D b in
theorem ranks (h : QuadraticOperator f Q.a Q.b) (hd : finrank W X = 2 * Fintype.card I) :
    finrank W (f.eigenspace Q.a) = Fintype.card I ∧
    finrank W (f.eigenspace Q.b) = Fintype.card I := by
  have hx := D.rank_le b Q.embedding Q.embedding_x
  have hy := D.rank_le b Q.other Q.other_x
  have he := (Submodule.prodEquivOfIsCompl _ _ h.isCompl).finrank_eq
  rw [Module.finrank_prod] at he
  omega

end QuadraticEvaluation

/-- Family consisting of a field basis and its multiples by the generator. -/
def jointFamily : I ⊕ I → M := Sum.elim b (fun i => (Q.x : L) • b i)

variable {alg Q ι f} (D : QuadraticEvaluation alg Q ι f)
    (h : QuadraticOperator f Q.a Q.b)
    (u : Basis I (WittVector p k) (f.eigenspace Q.a))
    (v : Basis I (WittVector p k) (f.eigenspace Q.b))

/-- Integral basis obtained by combining the two eigenspaces. -/
def jointBasis : Basis (I ⊕ I) W X :=
  (u.prod v).map (Submodule.prodEquivOfIsCompl _ _ h.isCompl)

/-- Evaluation on the full lattice. -/
def QuadraticEvaluation.matrix (d : Basis (I ⊕ I) W X) : Matrix (I ⊕ I) (I ⊕ I) F :=
  Matrix.of fun i j => D.form (1 ⊗ₜ[ℚ] jointFamily b Q i) (d j)

local notation "A₁" => evalMatrix alg b (onBasis alg u (D.restrict Q.a)) 1
local notation "A₂" => evalMatrix alg b (onBasis alg v (D.restrict Q.b)) 1

omit [NumberField L] [Algebra.IsQuadraticExtension ℚ L] [CharZero M] [PerfectRing k p] [DecidableEq I] [Fintype I] in
theorem QuadraticEvaluation.matrix_jointBasis :
    D.matrix b (jointBasis h u v) = Matrix.fromBlocks (A₁) (A₂) (ρ Q.a • (A₁)) (ρ Q.b • (A₂)) := by
  have h1 (i j : I) : D.form (1 ⊗ₜ[ℚ] ((Q.x : L) • b i)) (u j).val =
      Q.a • D.form (1 ⊗ₜ[ℚ] b i) (u j).val := by
    rw [D.generator, End.mem_eigenspace_iff.mp (u j).property, map_smul]
  have h2 (i j : I) : D.form (1 ⊗ₜ[ℚ] ((Q.x : L) • b i)) (v j).val =
      Q.b • D.form (1 ⊗ₜ[ℚ] b i) (v j).val := by
    rw [D.generator, End.mem_eigenspace_iff.mp (v j).property, map_smul]
  ext i j
  cases i <;> cases j <;>
    simp [matrix, jointFamily, jointBasis, evalMatrix, onBasis, restrict]
  · simpa using h1 _ _
  · simpa using h2 _ _

variable [IsCMField L]
omit [CharZero M] in
theorem QuadraticEvaluation.matrix_order :
    (D.matrix b (jointBasis h u v)).det ≠ 0 ∧
    wittOrder p k (D.matrix b (jointBasis h u v)).det =
      wittOrder p k (A₁).det + wittOrder p k (A₂).det := by
  have h1 := D.det_ne_zero b Q.embedding Q.embedding_x u
  have h2 := D.det_ne_zero b Q.other Q.other_x v
  have hn : ρ Q.b - ρ Q.a ≠ 0 := sub_ne_zero.mpr fun he => h.unit.ne_zero
    (sub_eq_zero.mpr ((IsFractionRing.injective W F) he.symm))
  rw [D.matrix_jointBasis]
  have hdet : (Matrix.fromBlocks (A₁) (A₂) (ρ Q.a • (A₁)) (ρ Q.b • (A₂))).det ≠ 0 := by
    rw [det_eigenBlocks]
    exact mul_ne_zero h1 (mul_ne_zero (pow_ne_zero _ hn) h2)
  exact ⟨hdet, (wittOrder_eigenBlocks _ _ _ _ h.unit hdet).2.2⟩

end CrystalPeriod
end Langlands.Shimura.PEL.KottwitzPointCount
