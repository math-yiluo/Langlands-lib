import Langlands.Endoscopy.Weighted.FacetRationalLift
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-! # Reduction of weighted matrices with deeper eigenvalues -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open scoped Matrix

universe r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type r} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F}
  {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "κ" => AlgebraicClosure k

/-- A geometric coefficient comes from the indicated tame filtration piece
and has the specified leading coefficient there. -/
def GradedEntry (P : TameGrading B) (d : ℚ) (x : K) (z : κ) : Prop :=
  ∃ t : P.graded.piece d, t.val.val = x ∧ P.graded.reduce d t = z

namespace GradedEntry

variable {d e : ℚ} {x y : SeparableClosure F} {z w : AlgebraicClosure k}

theorem zero (P : TameGrading B) (d : ℚ) : GradedEntry P d 0 0 :=
  ⟨0, rfl, map_zero _⟩

theorem one (P : TameGrading B) : GradedEntry P 0 1 1 :=
  ⟨⟨1, LiftGrade.one_mem_piece P⟩, rfl, LiftGrade.reduce_one P⟩

theorem of_deeper {t : B.tameField} (ht : (d : WithTop ℚ) < P.graded.val t) :
    GradedEntry P d t.val 0 :=
  ⟨⟨t, (P.graded.mem_piece _ _).mpr ht.le⟩, rfl, (P.graded.ker_reduce _ _).mpr ht⟩

theorem zero_of_left (h : GradedEntry P d 0 z) : z = 0 := by
  obtain ⟨t, ht, rfl⟩ := h
  have he : t = 0 := Subtype.ext (Subtype.ext ht)
  rw [he, map_zero]

theorem add (h : GradedEntry P d x z) (h' : GradedEntry P d y w) :
    GradedEntry P d (x + y) (z + w) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s + t, rfl, map_add _ _ _⟩

theorem sub (h : GradedEntry P d x z) (h' : GradedEntry P d y w) :
    GradedEntry P d (x - y) (z - w) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s - t, rfl, map_sub _ _ _⟩

theorem mul (h : GradedEntry P d x z) (h' : GradedEntry P e y w)
    {a : ℚ} (ha : d + e = a) : GradedEntry P a (x * y) (z * w) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨_, rfl, LiftGrade.reduce_mul P ha s t⟩

theorem intCast (P : TameGrading B) (m : ℤ) : GradedEntry P 0 (m : K) (m : κ) := by
  obtain ⟨t, ht, hz⟩ := one P
  refine ⟨m • t, ?_, ?_⟩
  · change (m • t.val : B.tameField).val = _
    rw [zsmul_eq_mul, MulMemClass.coe_mul]
    simp [ht]
  · rw [map_zsmul, hz, zsmul_eq_mul, mul_one]

theorem sum {ι : Type*} (s : Finset ι) (a : ι → K) (b : ι → κ)
    (h : ∀ i ∈ s, GradedEntry P d (a i) (b i)) :
    GradedEntry P d (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero P d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end GradedEntry

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A Laurent weight on the source and the target shifts the depth of each entry. -/
def GradedMatrix (P : TameGrading B) (v : ι → ℚ) (d : ℚ)
    (M : Matrix ι ι K) (N : Matrix ι ι κ) : Prop :=
  ∀ i j, GradedEntry P (d - v i + v j) (M i j) (N i j)

namespace GradedMatrix

variable {v : ι → ℚ} {d e : ℚ} {M M' : Matrix ι ι (SeparableClosure F)}
  {N N' : Matrix ι ι (AlgebraicClosure k)}

omit [Fintype ι] in
theorem diagonal {x : ι → K} {y : ι → κ} (h : ∀ i, GradedEntry P d (x i) (y i)) :
    GradedMatrix P v d (Matrix.diagonal x) (Matrix.diagonal y) := by
  intro i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, sub_add_cancel]
    exact h i
  rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]
  exact GradedEntry.zero P _

omit [Fintype ι] in
theorem one (P : TameGrading B) (v : ι → ℚ) : GradedMatrix P v 0 1 1 := by
  simpa only [Matrix.diagonal_one] using
    (diagonal (v := v) (x := fun _ => 1) (y := fun _ => 1) fun _ => GradedEntry.one P)

omit [DecidableEq ι] in
theorem mul (h : GradedMatrix P v d M N) (h' : GradedMatrix P v e M' N') :
    GradedMatrix P v (d + e) (M * M') (N * N') := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact GradedEntry.sum _ _ _ fun l _ => (h i l).mul (h' l j) (by ring)

omit [Fintype ι] [DecidableEq ι] in
theorem sub (h : GradedMatrix P v d M N) (h' : GradedMatrix P v d M' N') :
    GradedMatrix P v d (M - M') (N - N') :=
  fun i j => (h i j).sub (h' i j)

omit [Fintype ι] [DecidableEq ι] in
theorem add (h : GradedMatrix P v d M N) (h' : GradedMatrix P v d M' N') :
    GradedMatrix P v d (M + M') (N + N') :=
  fun i j => (h i j).add (h' i j)

omit [Fintype ι] [DecidableEq ι] in
theorem sum {α : Type*} [Fintype α] {a : α → Matrix ι ι K} {b : α → Matrix ι ι κ}
    (h : ∀ t, GradedMatrix P v d (a t) (b t)) :
    GradedMatrix P v d (∑ t, a t) (∑ t, b t) := by
  intro i j
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact GradedEntry.sum _ _ _ fun l _ => h l i j

omit [Fintype ι] [DecidableEq ι] in
theorem zero_of_left (h : GradedMatrix P v d 0 N) : N = 0 :=
  Matrix.ext fun i j => (h i j).zero_of_left

/-- A weighted reduction is nilpotent when the geometric matrix is conjugate
to a diagonal with entries of strictly greater depth. -/
theorem isNilpotent (h : GradedMatrix P v d M N) (Q : GL ι K) (x : ι → B.tameField)
    (hx : ∀ i, (d : WithTop ℚ) < P.graded.val (x i))
    (hQ : M = (Q : Matrix ι ι K) * Matrix.diagonal (fun i => (x i).val) *
      ((Q⁻¹ : GL ι K) : Matrix ι ι K)) : IsNilpotent N := by
  let conj (u : ι → K) := (Q : Matrix ι ι K) * Matrix.diagonal u *
    ((Q⁻¹ : GL ι K) : Matrix ι ι K)
  have cmul (u w : ι → K) : conj u * conj w = conj (fun i => u i * w i) := by
    simp only [conj, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (↑Q⁻¹ : Matrix ι ι K) (↑Q : Matrix ι ι K),
      Units.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal u),
      Matrix.diagonal_mul_diagonal]
  have shift (a : ι) :
      GradedMatrix P v d (conj (fun i => (x i).val - (x a).val)) N := by
    have hconst : Matrix.diagonal (fun _ : ι => (x a).val) = (x a).val • (1 : Matrix ι ι K) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hc : conj (fun i => (x i).val - (x a).val) =
        M - Matrix.diagonal (fun _ : ι => (x a).val) := by
      dsimp only [conj]
      rw [hQ, ← Matrix.diagonal_sub (fun i => (x i).val) (fun _ => (x a).val),
        Matrix.mul_sub, Matrix.sub_mul, hconst,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.mul_inv]
    have ha := diagonal (v := v) (x := fun _ => (x a).val) (y := fun _ => 0)
      fun _ => GradedEntry.of_deeper (hx a)
    rw [hc]
    simpa only [Matrix.diagonal_zero, sub_zero] using h.sub ha
  have prod (s : Finset ι) : ∃ u : ι → K, (∀ i ∈ s, u i = 0) ∧
      GradedMatrix P v (s.card * d) (conj u) (N ^ s.card) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1, by simp, ?_⟩
      simpa only [conj, Finset.card_empty, Nat.cast_zero, zero_mul, pow_zero,
        Matrix.diagonal_one, Matrix.mul_one, Units.mul_inv] using one P v
    | @insert a s ha ih =>
      obtain ⟨u, hu, hr⟩ := ih
      refine ⟨fun i => ((x i).val - (x a).val) * u i, ?_, ?_⟩
      · intro i hi
        dsimp only
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [sub_self, zero_mul]
        · rw [hu i hi, mul_zero]
      · rw [Finset.card_insert_of_notMem ha, pow_succ', Nat.cast_add, Nat.cast_one,
          add_mul, one_mul, add_comm, ← cmul]
        exact (shift a).mul hr
  obtain ⟨u, hu, hr⟩ := prod Finset.univ
  have hu' : u = fun _ => 0 := funext fun i => hu i (Finset.mem_univ i)
  simp only [hu', conj, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul] at hr
  exact ⟨_, hr.zero_of_left⟩

end GradedMatrix
end Langlands.Endoscopy.Weighted.Facet
