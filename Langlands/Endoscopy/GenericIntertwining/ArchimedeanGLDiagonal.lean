import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive
import Langlands.Representation.RealReductive.Instances.GeneralLinearStructureProof
import Langlands.Representation.Archimedean.SmoothHilbert

/-! # Diagonal rays and the minimal parabolic of a general linear group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Matrix
open scoped Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable (F : Type) [RCLike F] (n : ℕ)

local notation "M" => Matrix (Fin n) (Fin n) F

/-- Real diagonal matrices with entries in `F`. -/
def realDiagonal : (Fin n → ℝ) →ₗ[ℝ] M where
  toFun d := diagonal fun i => (d i : F)
  map_add' x y := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' t x := by
    ext i j
    by_cases h : i = j <;> simp [h, RCLike.real_smul_eq_coe_mul]

variable {F n}

private theorem diagonal_commute {x y : M} (hx : x ∈ (realDiagonal F n).range)
    (hy : y ∈ (realDiagonal F n).range) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  simp [realDiagonal, diagonal_mul_diagonal, mul_comm]

private theorem entry_commutator (x : Fin n → ℝ) (Y : M) (i j : Fin n) :
    (realDiagonal F n x * Y - Y * realDiagonal F n x) i j = (x i - x j) • Y i j := by
  rw [sub_smul, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul]
  simp [realDiagonal, diagonal_mul, mul_diagonal, mul_comm]

private theorem offDiagonal_zero {Y : M}
    (h : realDiagonal F n (fun i => i.val) * Y = Y * realDiagonal F n (fun i => i.val))
    {i j : Fin n} (hne : i ≠ j) : Y i j = 0 := by
  have he := entry_commutator (fun k => (k.val : ℝ)) Y i j
  rw [h, sub_self, Matrix.zero_apply, eq_comm, smul_eq_zero] at he
  exact he.resolve_left (sub_ne_zero.mpr (by exact_mod_cast (mt Fin.ext hne)))

private theorem mem_diagonal {Y : M} (hy : star Y = Y)
    (h : realDiagonal F n (fun i => i.val) * Y = Y * realDiagonal F n (fun i => i.val)) :
    Y ∈ (realDiagonal F n).range := by
  refine ⟨fun i => RCLike.re (Y i i), ?_⟩
  ext i j
  by_cases he : i = j
  · subst j
    have hc : star (Y i i) = Y i i := congrArg (fun Z : M => Z i i) hy
    obtain ⟨t, ht⟩ := RCLike.conj_eq_iff_real.mp hc
    simp [realDiagonal, ht]
  · simp [realDiagonal, diagonal_apply_ne _ he, offDiagonal_zero h he]

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) F)]
    (R : RealReductiveGroup (Matrix (Fin n) (Fin n) F) (GeneralLinear n F))
    (hU : R.toUnits = MonoidHom.id _)
    (hd : ∀ X, R.dagger X = star X)

include hU in
theorem mem_glLie (X : M) : X ∈ R.lieAlgebra := by
  refine R.mem_lieAlgebra.mpr fun t => ⟨generalLinearRealExp F n X t, ?_⟩
  rw [hU]
  rfl

/-- The lower triangular minimal pair, with increasing regular diagonal. -/
def diagonalPair : ParabolicPair R where
  splitPart := (realDiagonal F n).range
  splitPart_le := fun X _ => mem_glLie R hU X
  dagger_eq := by
    rintro X ⟨x, rfl⟩
    rw [hd]
    ext i j
    by_cases h : i = j <;> simp [realDiagonal, star_apply, h, Ne.symm]
  commute := fun _ hx _ hy => diagonal_commute hx hy
  mem_splitPart := by
    intro X _ hx hc
    rw [hd] at hx
    exact mem_diagonal hx (hc _ (mem_glLie R hU _) (fun _ hy =>
      diagonal_commute hy (LinearMap.mem_range_self _ _))).symm
  regular := realDiagonal F n (fun i => i.val)
  regular_mem := LinearMap.mem_range_self _ _
  regular_spec := by
    rintro Y _ h X ⟨x, rfl⟩
    apply sub_eq_zero.mp
    ext i j
    rw [entry_commutator, Matrix.zero_apply]
    by_cases he : i = j
    · simp [he]
    · rw [offDiagonal_zero h he, smul_zero]

local notation "P" => diagonalPair R hU hd

theorem diagonalPair_minimal : (P).IsMinimal := by
  intro X _ hx hc
  rw [hd] at hx
  exact mem_diagonal hx (hc _ (LinearMap.mem_range_self _ _))

/-- Parametrization of the split Lie algebra by the real diagonal entries. -/
def diagonalVector (x : Fin n → ℝ) : (P).splitPart :=
  ⟨realDiagonal F n x, LinearMap.mem_range_self _ _⟩

/-- The difference of the `i`th and `j`th diagonal entries. -/
def entryRoot (i j : Fin n) : Module.Dual ℝ (P).splitPart where
  toFun H := RCLike.re (H.val i i) - RCLike.re (H.val j j)
  map_add' X Y := by simp; ring
  map_smul' t X := by simp [mul_sub, RCLike.smul_re]

@[simp] theorem entryRoot_diagonalVector (i j : Fin n) (x : Fin n → ℝ) :
    entryRoot R hU hd i j (diagonalVector R hU hd x) = x i - x j := by
  simp [entryRoot, diagonalVector, realDiagonal]

private theorem diagonal_cases (H : (P).splitPart) : ∃ x, H = diagonalVector R hU hd x := by
  obtain ⟨x, hx⟩ := H.property
  exact ⟨x, Subtype.ext hx.symm⟩

theorem root_of_entry {α : Module.Dual ℝ (P).splitPart} {Y : M} (hY : Y ∈ (P).rootSpace α)
    {i j : Fin n} (hij : Y i j ≠ 0) : α = entryRoot R hU hd i j := by
  ext H
  obtain ⟨x, rfl⟩ := diagonal_cases R hU hd H
  rw [entryRoot_diagonalVector]
  have he := congrArg (fun Z : M => Z i j) (((P).mem_rootSpace.mp hY).2 (diagonalVector R hU hd x))
  change (realDiagonal F n x * Y - Y * realDiagonal F n x) i j = _ at he
  rw [entry_commutator] at he
  exact (smul_left_injective ℝ hij he).symm

theorem single_mem_rootSpace (i j : Fin n) (z : F) :
    Matrix.single i j z ∈ (P).rootSpace (entryRoot R hU hd i j) := by
  refine (P).mem_rootSpace.mpr ⟨mem_glLie R hU _, fun H => ?_⟩
  obtain ⟨x, rfl⟩ := diagonal_cases R hU hd H
  rw [entryRoot_diagonalVector]
  ext a b
  rw [Matrix.smul_apply]
  change (realDiagonal F n x * Matrix.single i j z - Matrix.single i j z * realDiagonal F n x) a b = _
  rw [entry_commutator, Matrix.single_apply]
  split
  · next h => rw [h.1, h.2]
  · simp

private theorem root_injective {i j a b : Fin n} (hij : i ≠ j)
    (he : entryRoot R hU hd i j = entryRoot R hU hd a b) : i = a ∧ j = b := by
  have h (x : Fin n → ℝ) : x i - x j = x a - x b := by
    simpa only [entryRoot_diagonalVector] using DFunLike.congr_fun he (diagonalVector R hU hd x)
  have hi := h (fun k => if k = i then 1 else 0)
  have hj := h (fun k => if k = j then 1 else 0)
  simp [hij, hij.symm] at hi hj
  constructor
  · by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at hi
    split at hi <;> norm_num at hi
  · by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at hj
    split at hj <;> norm_num at hj

theorem finrank_entryRoot (i j : Fin n) (hij : i ≠ j) :
    Module.finrank ℝ ((P).rootSpace (entryRoot R hU hd i j)) = Module.finrank ℝ F := by
  let f : (P).rootSpace (entryRoot R hU hd i j) →ₗ[ℝ] F :=
    { toFun := fun Y => Y.val i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := fun z =>
    ⟨⟨Matrix.single i j z, single_mem_rootSpace R hU hd i j z⟩, Matrix.single_apply_same _ _ _⟩
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro Y h
    apply Subtype.ext
    ext a b
    rw [Submodule.coe_zero, Matrix.zero_apply]
    by_contra hn
    obtain ⟨rfl, rfl⟩ := root_injective R hU hd hij (root_of_entry R hU hd Y.property hn)
    exact hn h
  exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq

private theorem entryRoot_regular (i j : Fin n) :
    entryRoot R hU hd i j (P).regularElement = (i.val : ℝ) - j.val :=
  entryRoot_diagonalVector R hU hd i j (fun k => (k.val : ℝ))

theorem entryRoot_positive {i j : Fin n} (h : j < i) :
    entryRoot R hU hd i j ∈ (P).positiveRoots := by
  have hp : 0 < entryRoot R hU hd i j (P).regularElement := by
    rw [entryRoot_regular]
    exact sub_pos.mpr (Nat.cast_lt.mpr h)
  refine ⟨⟨fun he => ?_, fun he => ?_⟩, hp⟩
  · rw [he, LinearMap.zero_apply] at hp
    exact hp.false
  · have hz := single_mem_rootSpace R hU hd i j 1
    rw [he, Submodule.mem_bot] at hz
    simpa using congrArg (fun Y : M => Y i j) hz

private theorem entryRoot_exhaust {α : Module.Dual ℝ (P).splitPart}
    (hα : α ∈ (P).positiveRoots) : ∃ i j : Fin n, j < i ∧ entryRoot R hU hd i j = α := by
  obtain ⟨Y, hY, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.2
  obtain ⟨i, j, hij⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra! hc
    exact hne (Matrix.ext hc)
  have he := root_of_entry R hU hd hY hij
  have hp := hα.2
  rw [he, entryRoot_regular] at hp
  exact ⟨i, j, Nat.cast_lt.mp (sub_pos.mp hp), he.symm⟩

/-- The half-sum for the lower triangular pair without the root multiplicity. -/
def diagonalRho (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * ((i.val : ℝ) - ((n : ℝ) - 1) / 2)

theorem diagonalRho_eq (x : Fin n → ℝ) : diagonalRho x = (1 / 2 : ℝ) *
    ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1),
      (x p.1 - x p.2) := by
  have hi (i : Fin n) : ∑ j : Fin n, (if j < i then x i else 0) = (i.val : ℝ) * x i := by
    rw [← Finset.sum_filter, show Finset.univ.filter (fun j => j < i) = Finset.Iio i by
      ext; simp, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  have hj (j : Fin n) : ∑ i : Fin n, (if j < i then x j else 0) =
      ((n : ℝ) - 1 - j.val) * x j := by
    rw [← Finset.sum_filter, show Finset.univ.filter (fun i => j < i) = Finset.Ioi j by
      ext; simp, Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul, Nat.cast_sub (by omega : j.val ≤ n - 1),
      Nat.cast_sub (Nat.succ_le_of_lt (Nat.zero_le j.val |>.trans_lt j.isLt)), Nat.cast_one]
  rw [Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.sum_comm (f := fun i j : Fin n => if j < i then x j else 0)]
  simp_rw [hi, hj]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  unfold diagonalRho
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The field degree accounts for the real dimension of each root space. -/
theorem diagonalPair_rho (x : Fin n → ℝ) :
    (P).rho (diagonalVector R hU hd x) = (Module.finrank ℝ F : ℝ) * diagonalRho x := by
  classical
  rw [(P).rho_apply, diagonalRho_eq, mul_left_comm (Module.finrank ℝ F : ℝ)]
  congr 1
  symm
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun (p : Fin n × Fin n) _ => entryRoot R hU hd p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Set.Finite.mem_toFinset]
    exact entryRoot_positive R hU hd (Finset.mem_filter.mp hp).2
  · intro p hp q _ he
    exact Prod.ext (root_injective R hU hd (Finset.mem_filter.mp hp).2.ne' he).1
      (root_injective R hU hd (Finset.mem_filter.mp hp).2.ne' he).2
  · intro α hα
    rw [Set.Finite.mem_toFinset] at hα
    obtain ⟨i, j, h, e⟩ := entryRoot_exhaust R hU hd hα
    exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, e⟩
  · intro p hp
    rw [finrank_entryRoot R hU hd _ _ (Finset.mem_filter.mp hp).2.ne', entryRoot_diagonalVector]

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
