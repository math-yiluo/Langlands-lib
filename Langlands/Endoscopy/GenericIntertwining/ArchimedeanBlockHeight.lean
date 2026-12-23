import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenFlags
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitLog
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # Recovering the split logarithm from determinants of Levi blocks -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair

open Langlands.RealReductive Langlands.Shimura SmoothModel
open scoped _root_.Matrix

variable {N : ℕ} {K : Type*} [RCLike K]
  [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G}
  {lab : Fin N → ℤ} (P : FlagPair R lab)

/-- A diagonal split part with a principal Levi block through `i` on which all
split directions are scalar. The support condition permits restriction of products. -/
structure SplitBlock (i : Fin N) where
  indices : Finset (Fin N)
  mem : i ∈ indices
  diag : ∀ X ∈ P.pair.splitPart, Matrix.IsDiag X
  scalar : ∀ X ∈ P.pair.splitPart, ∀ j ∈ indices, X j j = X i i
  support : ∀ z : P.pair.leviSubgroup, ∀ j ∈ indices, ∀ k ∉ indices, (R.toUnits z).val j k = 0

/-- Use an entire label block when the split directions are scalar on it. -/
def labelBlock (hs : P.HasScalarSplit) (i : Fin N) : P.SplitBlock i where
  indices := Finset.univ.filter fun j => lab j = lab i
  mem := by simp
  diag X hX := (hs X hX).1
  scalar X hX j hj := (hs X hX).2 j i (Finset.mem_filter.mp hj).2
  support z j hj k hk := P.block_of_mem_levi z.property j k (by
    intro e
    exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm.trans (Finset.mem_filter.mp hj).2⟩))

/-- Use joint weight spaces, which also separate the two split residual axes. -/
def weightBlock (hd : ∀ X ∈ P.pair.splitPart, Matrix.IsDiag X) (i : Fin N) : P.SplitBlock i := by
  classical
  refine ⟨Finset.univ.filter (fun j => ∀ X ∈ P.pair.splitPart, X j j = X i i),
    by simp, hd, ?_, ?_⟩
  · exact fun X hX j hj => (Finset.mem_filter.mp hj).2 X hX
  · intro z j hj k hk
    by_contra hn
    apply hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro X hX
    have hc := (P.pair.mem_leviUnits.mp (P.pair.toUnits_mem_leviUnits_iff.mpr z.property)).2 X hX
    have h := hc.symm
    rw [← (hd X hX).diagonal_diag, diagonal_commute_iff] at h
    exact (h j k hn).symm.trans ((Finset.mem_filter.mp hj).2 X hX)

namespace SplitBlock

variable {P} {i : Fin N} (B : P.SplitBlock i)

/-- Restriction of the Levi matrix to the specified rows and columns. -/
def matrix : P.pair.leviSubgroup →* Matrix B.indices B.indices K where
  toFun z := (R.toUnits z).val.submatrix Subtype.val Subtype.val
  map_one' := by
    rw [Subgroup.coe_one, map_one, Units.val_one, Matrix.submatrix_one _ Subtype.val_injective]
  map_mul' z w := by
    ext j k
    rw [Subgroup.coe_mul, map_mul, Units.val_mul, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.mul_apply]
    simp only [Matrix.submatrix_apply]
    rw [Finset.sum_coe_sort B.indices (fun r => (R.toUnits z).val j r * (R.toUnits w).val r k)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    rw [B.support z j j.2 r hr, zero_mul]

def determinant : P.pair.leviSubgroup →* Kˣ :=
  (Matrix.detMonoidHom.comp B.matrix).toHomUnits

theorem determinant_val (z : P.pair.leviSubgroup) : (B.determinant z : K) =
    ((R.toUnits z).val.submatrix (fun j : B.indices => j.val) Subtype.val).det := rfl

theorem continuous_determinant : Continuous B.determinant := by
  have hc : Continuous (fun z : P.pair.leviSubgroup => (B.determinant z : K)) :=
    ((Units.continuous_val.comp (R.isEmbedding.continuous.comp continuous_subtype_val)).matrix_submatrix
      (fun j : B.indices => j.val) (fun j : B.indices => j.val)).matrix_det
  exact Units.continuous_iff.mpr ⟨hc, hc.comp continuous_inv⟩

private theorem exp_det (X : P.pair.splitPart) :
    (B.determinant (P.pair.splitPartExp X) : K) = NormedSpace.exp (X.val i i) ^ B.indices.card := by
  rw [determinant_val, P.pair.coe_splitPartExp, R.coe_toUnits_exp]
  change ((NormedSpace.exp X.val).submatrix (fun j : B.indices => j.val) Subtype.val).det = _
  have he : NormedSpace.exp X.val = Matrix.diagonal (NormedSpace.exp X.val.diag) := by
    rw [← Matrix.exp_diagonal, (B.diag X X.2).diagonal_diag]
  rw [he, Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal]
  simp only [Function.comp_apply, Pi.coe_exp, Matrix.diag_apply]
  convert Finset.prod_const (s := (Finset.univ : Finset B.indices)) (NormedSpace.exp (X.val i i)) using 1
  · apply Finset.prod_congr rfl
    intro j _
    rw [B.scalar X X.2 j j.2]
  · simp

private theorem diag_real (hd : R.dagger = AlgebraInvolution.ofStar) (X : P.pair.splitPart)
    (i : Fin N) : (RCLike.re (X.val i i) : K) = X.val i i := by
  have h := P.pair.dagger_eq X X.2
  rw [hd] at h
  apply RCLike.conj_eq_iff_re.mp
  exact congrArg (fun A : Matrix (Fin N) (Fin N) K => A i i) h

/-- The logarithmic determinant weight has the field degree and the block size as factors. -/
theorem weight (hd : R.dagger = AlgebraInvolution.ofStar) (X : P.pair.splitPart) :
    characterWeight B.determinant B.continuous_determinant X =
      (Module.finrank ℝ K : ℝ) * (B.indices.card * RCLike.re (X.val i i)) := by
  have he : NormedSpace.exp (X.val i i) = (Real.exp (RCLike.re (X.val i i)) : K) := by
    rw [Real.exp_eq_exp_ℝ]
    exact ((NormedSpace.map_exp (algebraMap ℝ K) (continuous_algebraMap _ _) _).trans
      (congrArg NormedSpace.exp (diag_real (P := P) hd X i))).symm
  rw [characterWeight_apply, localAbs, exp_det, he, norm_pow, RCLike.norm_ofReal,
    abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.log_exp]

theorem log_det (hd : R.dagger = AlgebraInvolution.ofStar) (z : P.pair.leviSubgroup) :
    Real.log (localAbs (B.determinant z : K)) = (Module.finrank ℝ K : ℝ) *
      (B.indices.card * RCLike.re ((P.pair.splitCoord z).val i i)) := by
  rw [log_character_splitCoord B.determinant B.continuous_determinant, B.weight hd]

/-- An individual entry of the split logarithm in the classical matrix coordinates. -/
theorem splitCoord_apply (hd : R.dagger = AlgebraInvolution.ofStar) (z : P.pair.leviSubgroup) :
    (P.pair.splitCoord z).val i i =
      ((Real.log (localAbs (B.determinant z : K)) /
        ((Module.finrank ℝ K : ℝ) * B.indices.card) : ℝ) : K) := by
  have hn : 0 < B.indices.card := Finset.card_pos.mpr ⟨i, B.mem⟩
  have hf : 0 < Module.finrank ℝ K := Module.finrank_pos
  rw [B.log_det hd, ← mul_assoc, mul_div_cancel_left₀ _ (by positivity), diag_real (P := P) hd]

end SplitBlock

/-- Determinants on the specified blocks recover the entire split logarithm. -/
theorem splitCoord_eq_diagonal (hd : R.dagger = AlgebraInvolution.ofStar)
    (B : ∀ i, P.SplitBlock i) (z : P.pair.leviSubgroup) :
    (P.pair.splitCoord z).val = Matrix.diagonal (fun i =>
      ((Real.log (localAbs ((B i).determinant z : K)) /
        ((Module.finrank ℝ K : ℝ) * (B i).indices.card) : ℝ) : K)) := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    exact (B i).splitCoord_apply hd z
  · rw [(B i).diag _ (P.pair.splitCoord z).2 h]
    simp [h]

/-- These finitely many determinant tests suffice for membership in the zero Levi. -/
theorem mem_zeroLevi_iff_det (hd : R.dagger = AlgebraInvolution.ofStar)
    (B : ∀ i, P.SplitBlock i) (z : P.pair.leviSubgroup) :
    (z : G) ∈ P.pair.zeroLeviSubgroup ↔ ∀ i, localAbs ((B i).determinant z : K) = 1 := by
  constructor
  · intro hz i
    rw [localAbs, norm_of_zeroLevi _ (B i).continuous_determinant hz, one_pow]
  · intro h
    have he : P.pair.splitCoord z = 0 := by
      apply Subtype.ext
      rw [P.splitCoord_eq_diagonal hd B]
      simp [h]
    have hz := P.pair.mul_splitPartExp_inv_mem z
    rwa [he, P.pair.splitPartExp_zero, inv_one, mul_one] at hz

section SplitOrthogonal

variable (F : FormLie R) (hp : F.p = Fin.revPerm)

include hp in
theorem split_diagonal_of_rev : ∀ X ∈ P.pair.splitPart, Matrix.IsDiag X := by
  intro X hX
  apply F.split_diagonal P _ hX
  intro i j h hi hj
  rw [hp, Fin.revPerm_apply] at hi hj
  have hi' := congrArg Fin.val hi
  have hj' := congrArg Fin.val hj
  rw [Fin.val_rev] at hi' hj'
  exact (h (Fin.ext (by omega))).elim

variable (hc : F.c = 1) (hσ : F.σ = AlgEquiv.refl) (D : ResidualPlane lab)

/-- Either residual axis can be put first in `D`. Its determinant is a single entry. -/
def axisBlock (hp : F.p = Fin.revPerm) (hc : F.c = 1) (hσ : F.σ = AlgEquiv.refl) :
    P.SplitBlock D.a where
  indices := {D.a}
  mem := Finset.mem_singleton_self _
  diag := P.split_diagonal_of_rev F hp
  scalar X _ j hj := by rw [Finset.mem_singleton.mp hj]
  support z j hj k hk := by
    rw [Finset.mem_singleton.mp hj]
    obtain ⟨hb, ha⟩ := (D.mem_levi_iff F hp hc hσ P z).mp z.property
    by_cases h : lab k = 0
    · rw [(D.only k h).resolve_left (fun e => hk (Finset.mem_singleton.mpr e))]
      exact ha.1
    · exact hb D.a k (fun e => h (e.symm.trans D.zero))

include hp hc hσ in
theorem splitCoord_axis (z : P.pair.leviSubgroup) :
    (P.pair.splitCoord z).val D.a D.a =
      ((Real.log (localAbs ((R.toUnits z).val D.a D.a)) / (Module.finrank ℝ K : ℝ) : ℝ) : K) := by
  let B := P.axisBlock F D hp hc hσ
  have he : (B.determinant z : K) = (R.toUnits z).val D.a D.a := by
    let : Unique B.indices :=
      ⟨⟨⟨D.a, B.mem⟩⟩, fun j => Subtype.ext (Finset.mem_singleton.mp j.2)⟩
    rw [B.determinant_val, Matrix.det_unique]
    rfl
  have hcard : B.indices.card = 1 := Finset.card_singleton _
  rw [B.splitCoord_apply F.dagger, he, hcard, Nat.cast_one, mul_one]

end SplitOrthogonal
end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair
