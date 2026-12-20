import Langlands.Endoscopy.Parameter.BlockGamma
import Langlands.Endoscopy.Parameter.ArthurWeights
import Langlands.Correspondence.AssemblyDeterminant
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The block formula for the monodromy factor

The inverse of the given basis change transports covectors to block coordinates.
On inertia invariants the last monomial of each block gives the monodromy kernel.
The other monomials give the quotient, whose weights pair under reversal of their
indices. Both determinants can thus be evaluated using only the spectra of the
original Weil factors.
-/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.LocalFactor.WeilDeligne
open scoped Matrix
universe u v
namespace BlockGamma

section Coordinates

abbrev Row (n : ℕ) := Module.Dual ℂ (ULift.{v} (Fin n → ℂ))

variable {N r : ℕ} {h : Fin r → ℕ} (d : Fin r → ℕ+)
    (e : (Σ i, Fin (h i) × Fin (d i)) ≃ Fin N) (g : ComplexGL N)

def row (n : ℕ) : Row.{v} n ≃ₗ[ℂ] (Fin n → ℂ) :=
  (((Pi.basisFun ℂ (Fin n)).map ULift.moduleEquiv.symm).constr ℂ).symm

theorem row_act (A : Matrix (Fin N) (Fin N) ℂ) (x : Row.{v} N) (j : Fin N) :
    row N ((wdCoordinates N A).dualMap x) j = ∑ i, A i j * row N x i := by
  let f : (Fin N → ℂ) →ₗ[ℂ] ℂ := x.comp ULift.moduleEquiv.symm.toLinearMap
  change f (A *ᵥ (Pi.basisFun ℂ (Fin N) j)) = ∑ i, A i j * f (Pi.basisFun ℂ (Fin N) i)
  rw [Pi.basisFun_apply, Matrix.mulVec_single_one]
  conv => lhs; rw [← (Pi.basisFun ℂ (Fin N)).sum_repr (A.col j)]
  simp [map_sum]

def changeRow : Row.{v} N ≃ₗ[ℂ] Row.{v} N :=
  (LinearMap.GeneralLinearGroup.toLinearEquiv
    (Units.map (wdCoordinates N).toMonoidHom g⁻¹)).dualMap

theorem changeRow_act (A B : Matrix (Fin N) (Fin N) ℂ) (hg : g.val * A = B * g.val)
    (x : Row.{v} N) : changeRow g ((wdCoordinates N A).dualMap x) =
      (wdCoordinates N B).dualMap (changeRow g x) := by
  have he : A * (g⁻¹).val = (g⁻¹).val * B := by
    calc
      _ = (g⁻¹).val * (g.val * A) * (g⁻¹).val := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [hg, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  apply LinearMap.ext
  intro y
  change x (wdCoordinates N A (wdCoordinates N (g⁻¹).val y)) =
    x (wdCoordinates N (g⁻¹).val (wdCoordinates N B y))
  exact congrArg x (LinearMap.congr_fun (by rw [← map_mul, ← map_mul, he] :
    wdCoordinates N A * wdCoordinates N (g⁻¹).val = wdCoordinates N (g⁻¹).val * wdCoordinates N B) y)

/-- Pull covectors back along the inverse basis change, then group by block and monomial. -/
def split : Row.{v} N ≃ₗ[ℂ] (∀ i, Fin (d i) → Row.{v} (h i)) :=
  ((changeRow g).trans (row N)).trans
    ((show (Fin N → ℂ) ≃ₗ[ℂ] (∀ i, Fin (d i) → Fin (h i) → ℂ) from
      { toFun := fun x i j k => x (e ⟨i,k,j⟩)
        invFun := fun y k => y (e.symm k).1 (e.symm k).2.2 (e.symm k).2.1
        left_inv := by intro x; funext k; simp
        right_inv := by
          intro y
          funext i j k
          exact congrArg (fun a : Σ i, Fin (h i) × Fin (d i) => y a.1 a.2.2 a.2.1)
            (e.symm_apply_apply ⟨i,k,j⟩)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }).trans
      (LinearEquiv.piCongrRight fun i => LinearEquiv.piCongrRight fun _ => (row (h i)).symm))

theorem row_split (x : Row.{v} N) (i : Fin r) (j : Fin (d i)) (k : Fin (h i)) :
    row (h i) (split d e g x i j) k = row N (changeRow g x) (e ⟨i,k,j⟩) :=
  congrFun ((row (h i)).apply_symm_apply _) k

theorem split_act (A : Matrix (Fin N) (Fin N) ℂ)
    (B : ∀ i, Matrix (Fin (h i) × Fin (d i)) (Fin (h i) × Fin (d i)) ℂ)
    (hg : g.val * A = Matrix.reindex e e (Matrix.blockDiagonal' B) * g.val) (x : Row.{v} N)
    (i : Fin r) (j : Fin (d i)) (k : Fin (h i)) :
    row (h i) (split d e g ((wdCoordinates N A).dualMap x) i j) k =
      ∑ l, ∑ m, B i (l,m) (k,j) * row (h i) (split d e g x i m) l := by
  rw [row_split, changeRow_act g _ _ hg, row_act, ← Equiv.sum_comp e, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · rw [Fintype.sum_prod_type]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.blockDiagonal'_apply_eq, row_split]
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [Matrix.reindex_apply, Matrix.blockDiagonal'_apply_ne _ _ _ ha]
  · simp

end Coordinates

section Blocks
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    {N r : ℕ} (φ : LRep nonarchimedean (weilSubgroup F E) N) {h : Fin r → ℕ}
    (τ : ∀ i, LRep nonarchimedean (weilSubgroup F E) (h i)) (c : Fin r → ℤ)
    (d : Fin r → ℕ+) (e : (Σ i, Fin (h i) × Fin (d i)) ≃ Fin N) (g : ComplexGL N)
    (ht : ∀ i (x : SL₂), (τ i).val (1, x) = 1)
    (hg : ∀ t : weilSubgroup F E × SL₂, g.val * (φ.val t).val =
      Matrix.reindex e e (blockFamily F E τ c d t) * g.val)

/-- The derivative at the upper root in the monomial basis. -/
def step (n : ℕ+) (i j : Fin n) : ℂ := if j.val = i.val + 1 then j.val else 0

open Polynomial GlobalGL in
-- The upper-root calculation in `SpecialDeligne` gives this derivative
-- directly from the binomial coefficients, before the divided-power change of basis.
theorem step_deriv (n : ℕ+) (i j : Fin n) :
    HasDerivAt (fun z => arthurEntry n (deligneRoot z) i j) (step n i j) 0 := by
  have he (z : ℂ) : arthurEntry n (deligneRoot z) i j =
      z ^ (j.val - i.val) * (j.val.choose i.val : ℂ) := by
    simp [arthurEntry, deligneRoot, add_comm (C z), coeff_X_add_C_pow]
  simp only [he, step]
  have h := ((hasDerivAt_id' (0 : ℂ)).pow (j.val - i.val)).mul_const (j.val.choose i.val : ℂ)
  by_cases hj : j.val = i.val + 1
  · simpa [hj, Nat.choose_succ_self_right] using h
  · rw [ite_eq_right hj]
    by_cases hji : j.val ≤ i.val
    · simpa [Nat.sub_eq_zero_of_le hji] using h
    · have hn : j.val - i.val - 1 ≠ 0 := by omega
      simpa [zero_pow hn] using h

def differential (h : Fin r → ℕ) (d : Fin r → ℕ+) (i : Fin r) :
    Matrix (Fin (h i) × Fin (d i)) (Fin (h i) × Fin (d i)) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 then step (d i) a.2 b.2 else 0

def blocks (t : weilSubgroup F E × SL₂) (i : Fin r) :
    Matrix (Fin (h i) × Fin (d i)) (Fin (h i) × Fin (d i)) ℂ :=
  Matrix.of (blockEntry F E (τ i) (c i) (d i) t)

theorem family_deriv (a b : Σ i, Fin (h i) × Fin (d i)) :
    HasDerivAt (fun z => blockFamily F E τ c d (1,deligneRoot z) a b)
      (Matrix.blockDiagonal' (differential h d) a b) 0 := by
  change HasDerivAt (fun z => Matrix.blockDiagonal' (blocks F E τ c d (1,deligneRoot z)) a b) _ _
  obtain ⟨i,k,m⟩ := a
  obtain ⟨j,l,n⟩ := b
  by_cases hij : i = j
  · subst j
    have he : (τ i).val (1,1) = 1 := map_one _
    simp only [Matrix.blockDiagonal'_apply_eq, blocks, blockEntry, he, Units.val_one,
      Matrix.one_apply, map_one, Complex.ofReal_one, one_zpow, mul_one, differential, Matrix.of_apply]
    split_ifs
    · simp only [one_mul]; exact step_deriv _ _ _
    · simp only [zero_mul]; exact hasDerivAt_const _ _
  · simp only [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    exact hasDerivAt_const _ _

include hg in
theorem intertwine_N : g.val * deligneMonodromy φ =
    Matrix.reindex e e (Matrix.blockDiagonal' (differential h d)) * g.val := by
  ext i j
  have hl : HasDerivAt (fun z => (g.val * rootAction φ z) i j)
      ((g.val * deligneMonodromy φ) i j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_rootAction φ k j).const_mul _
  simp only [rootAction, hg] at hl
  apply hl.unique
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (family_deriv F E τ c d (e.symm i) (e.symm k)).mul_const _

/-- The first `n-1` indices and the remaining index. -/
def front (n : ℕ+) (j : Fin (n.val-1)) : Fin n := ⟨j.val, by omega⟩
def topIndex (n : ℕ+) : Fin n := ⟨n.val-1, by have := n.pos; omega⟩

theorem shift_zero (n : ℕ+) (x : Fin n → ℂ) :
    (∀ j, ∑ m, step n m j * x m = 0) ↔ ∀ k, x (front n k) = 0 := by
  constructor
  · intro hx k
    let j : Fin n := ⟨k.val + 1, by omega⟩
    specialize hx j
    rw [Finset.sum_eq_single (front n k)] at hx
    · simp only [step, front, j, ite_true] at hx
      exact (mul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    · intro m _ hm
      have hne : j.val ≠ m.val + 1 := fun he => hm (Fin.ext (Nat.succ.inj he.symm))
      simp [step, hne]
    · simp
  · intro hx j
    apply Finset.sum_eq_zero
    intro m _
    unfold step
    split_ifs with he
    · rw [show x m = 0 from hx ⟨m.val, by omega⟩, mul_zero]
    · exact zero_mul _

-- The sign of the negative transpose disappears in the zero condition.
include hg in
theorem kernel_iff (x : Row.{max u v} N) :
    (artinFactorPair.{u,v} F E φ).monodromy x = 0 ↔
      ∀ i k, split d e g x i (front (d i) k) = 0 := by
  change -((wdCoordinates N (deligneMonodromy φ)).dualMap x) = 0 ↔ _
  rw [neg_eq_zero, ← (split d e g).map_eq_zero_iff, funext_iff]
  apply forall_congr'
  intro i
  simp only [Pi.zero_apply]
  have he (a : Fin (d i) → Row.{max u v} (h i)) : a = 0 ↔
      ∀ l j, row (h i) (a j) l = 0 := by
    rw [funext_iff, forall_comm]
    simp only [Pi.zero_apply]
    exact forall_congr' fun j => by rw [← (row (h i)).map_eq_zero_iff, funext_iff]; rfl
  rw [he, show (∀ k, split d e g x i (front (d i) k) = 0) ↔
      ∀ l k, row (h i) (split d e g x i (front (d i) k)) l = 0 by
        rw [forall_comm (α := Fin (h i))]
        exact forall_congr' fun k => by rw [← (row (h i)).map_eq_zero_iff, funext_iff]; rfl]
  apply forall_congr'
  intro l
  refine Iff.trans ?_ (shift_zero (d i) fun j => row (h i) (split d e g x i j) l)
  apply forall_congr'
  intro j
  rw [split_act d e g _ (differential h d) (intertwine_N F E φ τ c d e g hg), Finset.sum_comm]
  simp [differential, ite_mul]

include ht in
theorem trivial_N (i : Fin r) : (artinFactorPair.{u,v} F E (τ i)).monodromy = 0 := by
  have hm : deligneMonodromy (τ i) = 0 := by
    ext k l
    change deriv (fun z => ((τ i).val (1,deligneRoot z)).val k l) 0 = 0
    simp [ht]
  change -(wdCoordinates (h i) (deligneMonodromy (τ i))).dualMap = _
  rw [hm, map_zero]
  ext x y
  change -x 0 = 0
  simp

def weight (R : ℂ) (a : ℤ) (n : ℕ+) (j : Fin n) : ℂ :=
  R ^ (-a) * (R ^ (n.val - 1 - j.val) * R⁻¹ ^ j.val)

include ht hg in
theorem split_weil (w : weilSubgroup F E) (x : Row.{max u v} N) (i : Fin r) (j : Fin (d i)) :
    split d e g ((artinFactorPair.{u,v} F E φ).representation w x) i j =
      weight ((artinNorm F E).half w) (c i) (d i) j •
        (artinFactorPair.{u,v} F E (τ i)).representation w (split d e g x i j) := by
  let t : weilSubgroup F E × SL₂ := (w⁻¹,(geometricNorm F E).diagonal w⁻¹)
  have he : (τ i).val t = (τ i).val (w⁻¹,1) := by
    have heq : t = (w⁻¹, (1 : SL₂)) * (1, t.2) := Prod.ext (mul_one _).symm (one_mul _).symm
    rw [heq, map_mul, ht, mul_one]
  have hh : (geometricNorm F E).half w⁻¹ = (artinNorm F E).half w := by
    change (artinNorm F E).half (w⁻¹)⁻¹ = _
    rw [inv_inv]
  apply (row (h i)).injective
  funext k
  change row (h i) (split d e g ((wdCoordinates N (φ.val t).val).dualMap x) i j) k =
    row (h i) (weight ((artinNorm F E).half w) (c i) (d i) j •
      ((wdCoordinates (h i) ((τ i).val t).val).dualMap (split d e g x i j) : Row.{max u v} (h i))) k
  rw [split_act d e g _ (blocks F E τ c d t) (hg t), he, (row (h i)).map_smul, Pi.smul_apply,
    smul_eq_mul, row_act, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [blocks, Matrix.of_apply, blockEntry, t, arthurEntry_diagonal,
    WeilNorm.arthurWeight_apply, hh, map_inv (artinNorm F E).half, Complex.ofReal_inv, weight, zpow_neg,
    inv_zpow, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

open CommonClosureSpectral in
theorem half_on_inertia (w : inertia F E) : (artinNorm F E).half w.val = 1 := by
  have hw : baseDegree F E w.val = 1 := w.property
  change Real.sqrt ((F.canonicalTopologicalData.residueCardinality : ℝ) ^
    (baseDegree F E w.val).toAdd) = 1
  simp [hw]

theorem half_on_frobenius (Φ : GeometricFrobenius F E) :
    (artinNorm F E).half Φ.val = Real.sqrt (residueCardinality F E) := by
  change Real.sqrt ((padicNorm F).norm Φ.val.val) = _
  apply congrArg Real.sqrt
  apply Complex.ofReal_injective
  rw [padicNorm_complex]
  change (normCharacter F E Φ.val : ℂ)⁻¹ = _
  rw [Φ.property, Units.val_inv_eq_inv_val, inv_inv, Weil.Local.residueCardinalityUnit_val,
    residueCardinality, Complex.ofReal_natCast]

include ht hg in
theorem split_inertia (w : inertia F E) (x : Row.{max u v} N) (i : Fin r) (j : Fin (d i)) :
    split d e g ((artinFactorPair.{u,v} F E φ).representation w.val x) i j =
      (artinFactorPair.{u,v} F E (τ i)).representation w.val (split d e g x i j) := by
  rw [split_weil F E φ τ c d e g ht hg]
  simp [half_on_inertia, weight]
  rfl

abbrev Fixed (n : ℕ) (ρ : LRep nonarchimedean (weilSubgroup F E) n) :=
  (artinFactorPair.{u,v} F E ρ).inertiaKernelRepresentation (inertia F E)

set_option maxHeartbeats 800000 in
include ht hg in
/-- Simultaneous coordinates for the fixed space, the kernel condition and Frobenius. -/
theorem decompose (Φ : GeometricFrobenius F E) :
    ∃ b : inertiaRepresentation (artinFactorPair.{u,v} F E φ) (inertia F E) ≃ₗ[ℂ]
        (∀ i, Fin (d i) → Fixed.{u,v} F E (h i) (τ i)),
      (∀ x, x ∈ kernelInInvariants (artinFactorPair F E φ) (inertia F E) ↔
        ∀ i k, b x i (front (d i) k) = 0) ∧
      ∀ x i j, b (inertiaOperator (artinFactorPair F E φ) (inertia F E) Φ.val x) i j =
        weight (Real.sqrt (residueCardinality F E)) (c i) (d i) j •
          kernelOperator (artinFactorPair F E (τ i)) (inertia F E) Φ.val (b x i j) := by
  let A := artinFactorPair.{u,v} F E φ
  let I := inertia F E
  let K := fun i => Fixed.{u,v} F E (h i) (τ i)
  let f : inertiaRepresentation A I →ₗ[ℂ] (∀ i, Fin (d i) → K i) :=
    { toFun := fun x i j => ⟨⟨split d e g x.val i j, by
        change (artinFactorPair.{u,v} F E (τ i)).monodromy _ = 0
        rw [trivial_N F E τ ht]
        rfl⟩, by
          intro w
          apply Subtype.ext
          exact (split_inertia F E φ τ c d e g ht hg w x.val i j).symm.trans
            (congrArg (fun y => split d e g y i j) (x.property w))⟩
      map_add' := by
        intro x y
        funext i j
        apply Subtype.ext
        apply Subtype.ext
        exact congrFun (congrFun (map_add (split d e g) x.val y.val) i) j
      map_smul' := by
        intro a x
        funext i j
        apply Subtype.ext
        apply Subtype.ext
        exact congrFun (congrFun (map_smul (split d e g) a x.val) i) j }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply (split d e g).injective
      funext i j
      exact congrArg (fun a : K i => a.val.val) (congrFun (congrFun hxy i) j)
    · intro y
      obtain ⟨x,hx⟩ := (split.{max u v} d e g).surjective (fun i j => (y i j).val.val)
      have hi : ∀ w : I, A.representation w.val x = x := by
        intro w
        apply (split d e g).injective
        funext i j
        rw [split_inertia F E φ τ c d e g ht hg w, hx]
        exact congrArg Subtype.val ((y i j).property w)
      refine ⟨⟨x,hi⟩, ?_⟩
      funext i j
      apply Subtype.ext
      apply Subtype.ext
      exact congrFun (congrFun hx i) j
  refine ⟨LinearEquiv.ofBijective f hf, ?_, ?_⟩
  · intro x
    refine (kernel_iff F E φ τ c d e g hg x.val).trans ?_
    refine forall_congr' fun i => forall_congr' fun k => ⟨fun h => ?_, fun h => ?_⟩
    · exact Subtype.ext (Subtype.ext h)
    · exact congrArg (fun a : K i => a.val.val) h
  · intro x i j
    apply Subtype.ext
    apply Subtype.ext
    have he := split_weil F E φ τ c d e g ht hg Φ.val x.val i j
    rw [half_on_frobenius] at he
    exact he

end Blocks

section Factors

variable {r : ℕ} {K : Fin r → Type v} [∀ i, AddCommGroup (K i)] [∀ i, Module ℂ (K i)]
    [∀ i, Module.Finite ℂ (K i)]

theorem det_coord {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (b : V ≃ₗ[ℂ] (∀ i, K i)) (f : Module.End ℂ V) (a : ∀ i, Module.End ℂ (K i))
    (h : ∀ x i, b (f x) i = a i (b x i)) : f.det = ∏ i, (a i).det := by
  have he : b.toLinearMap ∘ₗ f ∘ₗ b.symm.toLinearMap = LinearMap.piMap a := by
    apply LinearMap.ext
    intro x
    funext i
    change b (f (b.symm x)) i = a i (x i)
    rw [h, b.apply_symm_apply]
  rw [← LinearMap.det_conj f b, he, Correspondence.AssemblyDeterminant.det_piMap_fin]

variable {G : Type*} [Group G] {ν : G →* ℂˣ} (A : WeilDeligneRepresentation ℂ G ν)
    (I : Subgroup G) [I.Normal] (Φ : G) (d : Fin r → ℕ+)
    (w : ∀ i, Fin (d i) → ℂ) (a : ∀ i, Module.End ℂ (K i))
    (b : inertiaRepresentation A I ≃ₗ[ℂ] (∀ i, Fin (d i) → K i))
    (hb : ∀ x, x ∈ kernelInInvariants A I ↔ ∀ i k, b x i (front (d i) k) = 0)
    (hf : ∀ x i j, b (inertiaOperator A I Φ x) i j = w i j • a i (b x i j))

include hb hf in
theorem kernel_det (T : ℂ) :
    LinearMap.det (1 - T • kernelOperator A I Φ) =
      ∏ i, LinearMap.det (1 - (T * w i (topIndex (d i))) • a i) := by
  let f : kernelInInvariants A I →ₗ[ℂ] (∀ i, K i) :=
    { toFun := fun x i => b x.val i (topIndex (d i))
      map_add' := by intro x y; funext i; simp
      map_smul' := by intro t x; funext i; simp }
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply b.injective
      funext i j
      by_cases hj : j.val < (d i).val-1
      · exact ((hb _).mp x.property i ⟨j.val,hj⟩).trans ((hb _).mp y.property i ⟨j.val,hj⟩).symm
      · rw [show j = topIndex (d i) from Fin.ext (by change j.val = (d i).val-1; omega)]
        exact congrFun hxy i
    · intro y
      obtain ⟨x,hx⟩ := b.surjective (fun i j => if j.val < (d i).val-1 then 0 else y i)
      have hm : x ∈ kernelInInvariants A I := by
        rw [hb, hx]
        intro i k
        exact ite_eq_left k.isLt
      refine ⟨⟨x,hm⟩, ?_⟩
      funext i
      change b x i (topIndex (d i)) = _
      rw [hx]
      exact ite_eq_right (lt_irrefl _)
  let e := (kernelInInvariantsEquiv A I).symm.trans (LinearEquiv.ofBijective f hbij)
  refine det_coord e _ _ ?_
  intro x i
  rw [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, map_sub, map_smul,
    Pi.sub_apply, Pi.smul_apply, LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
    ← smul_smul]
  exact congrArg (fun z => e x i - T • z) (hf ((kernelInInvariantsEquiv A I).symm x).val i
    (topIndex (d i)))

include hb hf in
theorem quotient_det (T : ℂ) :
    LinearMap.det (T • (-quotientOperator A I Φ)) =
      ∏ i, ∏ k : Fin ((d i).val-1), LinearMap.det ((-T * w i (front (d i) k)) • a i) := by
  let f : inertiaRepresentation A I →ₗ[ℂ] (∀ i, Fin ((d i).val-1) → K i) :=
    { toFun := fun x i k => b x i (front (d i) k)
      map_add' := by intro x y; funext i k; simp
      map_smul' := by intro t x; funext i k; simp }
  have hker : kernelInInvariants A I = LinearMap.ker f := by
    ext x
    rw [hb, LinearMap.mem_ker]
    exact ⟨fun h => funext fun i => funext (h i), fun h i => congrFun (congrFun h i)⟩
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := b.surjective
      (fun i j => if h : j.val < (d i).val-1 then y i ⟨j.val,h⟩ else 0)
    refine ⟨x, ?_⟩
    funext i k
    change b x i (front (d i) k) = _
    rw [hx]
    exact dite_eq_left k.isLt
  let e : quotientRepresentation A I ≃ₗ[ℂ] (∀ i, Fin ((d i).val-1) → K i) :=
    (Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hs)
  let l (i : Fin r) (k : Fin ((d i).val-1)) := (-T * w i (front (d i) k)) • a i
  have he (x : quotientRepresentation A I) (i : Fin r) :
      e ((T • (-quotientOperator A I Φ)) x) i = LinearMap.piMap (l i) (e x i) := by
    rw [LinearMap.smul_apply, LinearMap.neg_apply, map_smul, map_neg]
    obtain ⟨y,rfl⟩ := (kernelInInvariants A I).mkQ_surjective x
    funext k
    change T • -b (inertiaOperator A I Φ y) i (front (d i) k) =
      (-T * w i (front (d i) k)) • a i (b y i (front (d i) k))
    rw [hf, mul_smul, neg_smul, smul_neg]
  rw [det_coord e _ (fun i => LinearMap.piMap (l i)) he]
  exact Finset.prod_congr rfl fun i _ => Correspondence.AssemblyDeterminant.det_piMap_fin _ _ (l i)

end Factors

section Spectrum
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (a : Module.End ℂ V)

theorem roots_card : a.charpoly.roots.card = Module.finrank ℂ V := by
  rw [← (IsAlgClosed.splits a.charpoly).natDegree_eq_card_roots, LinearMap.charpoly_natDegree]

theorem det_scaled (t : ℂ) :
    LinearMap.det (t • a) = (a.charpoly.roots.map fun z => t * z).prod := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  have h : a.det = a.charpoly.roots.prod := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_eq_prod_roots_charpoly,
      LinearMap.charpoly_toMatrix]
  rw [LinearMap.det_smul, h, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    roots_card]
  simp

theorem det_euler (t : ℂ) :
    LinearMap.det (1 - t • a) = (a.charpoly.roots.map fun z => 1 - t * z).prod := by
  by_cases ht : t = 0
  · simp [ht]
  have he : 1 - t • a = t • (algebraMap ℂ (Module.End ℂ V) t⁻¹ - a) := by
    rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, mul_inv_cancel₀ ht, one_smul]
  have hs := IsAlgClosed.splits a.charpoly
  rw [he, LinearMap.det_smul, ← LinearMap.eval_charpoly,
    hs.eval_eq_prod_roots_of_monic a.charpoly_monic]
  have h (z : ℂ) : 1 - t * z = t * (t⁻¹ - z) := by rw [mul_sub, mul_inv_cancel₀ ht]
  simp only [h, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, roots_card]

/-- The exponents on the first `n-1` coordinates have mean one when `n > 1`.
Reversing the indices proves the product formula also for the empty product. -/
theorem weight_prod (R : ℂ) (hR : R ≠ 0) (c : ℤ) (n : ℕ+) (T z : ℂ) :
    (∏ k, -T * weight R c n (front n k) * z) = (-(R * T * (z * R ^ (-c)))) ^ (n.val-1) := by
  let m := n.val-1
  have h (k : Fin m) : -T * weight R c n (front n k) * z =
      -(R * T * (z * R ^ (-c))) * (R ^ k.rev.val / R ^ k.val) := by
    have he : n.val - 1 - k.val = k.rev.val + 1 := by rw [Fin.val_rev]; dsimp [m] at *; omega
    simp only [weight, front, he, pow_succ, inv_pow, div_eq_mul_inv]
    ring
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib,
    show (∏ k : Fin m, R ^ k.rev.val) = ∏ k : Fin m, R ^ k.val from
      Equiv.prod_comp Fin.revPerm (fun k : Fin m => R ^ k.val),
    div_self (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hR), mul_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem quotient_roots (R : ℂ) (hR : R ≠ 0) (c : ℤ) (n : ℕ+) (T : ℂ) :
    (∏ k, LinearMap.det ((-T * weight R c n (front n k)) • a)) =
      (a.charpoly.roots.map fun z => (-(R * T * (z * R ^ (-c)))) ^ (n.val-1)).prod := by
  simp_rw [det_scaled]
  generalize a.charpoly.roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Finset.prod_mul_distrib, ih,
      weight_prod R hR]

end Spectrum

/-- The argument of the Euler denominator. -/
def point (q : ℝ) (s : ℂ) : ℂ := Complex.exp (-s * Real.log q)

theorem point_shift (q : ℝ) (hq : 0 < q) (s : ℂ) :
    point q (1+s) = point q s / (Real.sqrt q : ℂ) ^ 2 := by
  unfold point
  rw [← Complex.ofReal_pow, Real.sq_sqrt hq.le,
    show -(1+s) * (Real.log q : ℂ) = -s * Real.log q + -(Real.log q : ℂ) by ring,
    Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hq, div_eq_mul_inv]

/-- Combine the three determinants of a single block without cancelling Euler factors. -/
theorem block_det {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (a : Module.End ℂ V) (q : ℝ) (hq : 0 < q) (c : ℤ) (n : ℕ+) (s : ℂ) :
    let R : ℂ := Real.sqrt q
    let W := weight R c n
    (∏ k, LinearMap.det ((-point q s * W (front n k)) • a)) *
      LinearMap.det (1 - (point q s * W (topIndex n)) • a) /
      LinearMap.det (1 - (point q (1+s) * W (topIndex n)) • a) =
    (a.charpoly.roots.map fun z => blockTerm q (z * R ^ (-c)) n s).prod := by
  dsimp only
  have hR : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  rw [quotient_roots _ _ hR, det_euler, det_euler, point_shift q hq,
    ← Multiset.prod_map_mul, ← Multiset.prod_map_div]
  apply congrArg Multiset.prod
  apply congrArg (fun f : ℂ → ℂ => a.charpoly.roots.map f)
  funext z
  have he : n.val + 1 = n.val-1 + 2 := by have := n.pos; omega
  simp only [blockTerm, weight, topIndex, Nat.sub_self, pow_zero, one_mul, inv_pow, point, he,
    pow_add, div_eq_mul_inv, mul_inv_rev]
  ring

open Langlands.Endoscopy.LocalFactor in
theorem monodromy_det {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    {N : ℕ} (φ : LRep nonarchimedean (weilSubgroup F E) N) (s : ℂ) :
    let A := artinFactorPair.{u,v} F E φ
    let I := inertia F E
    let Φ := (parameterFrobenius F E).val
    let q := residueCardinality F E
    monodromyFactor.{u,v} F E φ s =
      LinearMap.det (point q s • (-quotientOperator A I Φ)) *
      LinearMap.det (1 - point q s • kernelOperator A I Φ) /
      LinearMap.det (1 - point q (1+s) • kernelOperator A I Φ) := by
  have hl (z : ℂ) : pairL F E (artinFactorPair.{u,v} F E φ) (parameterFrobenius F E) z =
      (LinearMap.det (1 - point (residueCardinality F E) z •
        kernelOperator (artinFactorPair.{u,v} F E φ) (inertia F E) (parameterFrobenius F E).val))⁻¹ := by
    rw [← Langlands.LocalFactor.eulerPolynomial_eval]
    rfl
  dsimp only [monodromyFactor, arthurGamma]
  rw [quotientValue_det, hl, hl, div_inv_eq_mul, div_eq_mul_inv, mul_right_comm]
  rfl

end BlockGamma

open BlockGamma in
/-- The monodromy determinant and the two Euler factors of a block-diagonal parameter. -/
theorem blockGamma : BlockGammaStatement.{u,v} := by
  intro p hp F E N r φ h τ c d e g ht hg s
  let Φ := parameterFrobenius F E
  let q := residueCardinality F E
  let a := fun i => kernelOperator (artinFactorPair.{u,v} F E (τ i)) (inertia F E) Φ.val
  let w := fun i => weight (Real.sqrt q) (c i) (d i)
  obtain ⟨b,hb,hf⟩ := decompose.{u,v} F E φ τ c d e g ht hg Φ
  have hd := kernel_det _ _ _ d w a b hb hf
  have hq := quotient_det _ _ _ d w a b hb hf
  rw [monodromy_det]
  dsimp only
  rw [hq, hd, hd, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => block_det (a i) q (residueCardinality_pos F E) (c i) (d i) s

end Langlands.Endoscopy.Parameter
