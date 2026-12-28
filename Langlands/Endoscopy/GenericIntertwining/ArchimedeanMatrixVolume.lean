import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMatrixFrame
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryVolume
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanTits

/-! # Weighted matrix entries and the action of monomial representatives -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.MatrixFrame
open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup SmoothModel Module
open SelfDualBlocks
open scoped _root_.Matrix
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {N : ℕ} {K : Type*} [RCLike K]
local notation "Mat" => Matrix (Fin N) (Fin N) K
variable [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G} {P Q : ParabolicPair R}
  {d : Fin N → Fin N → ℝˣ}

def Data.frame (h : Data P d) : EntryFrame P (read d) :=
  ⟨h.raw.paired, separates d, h.entries⟩

def Data.fromSplitting (h : Data P d) (hs : Q.splitPart ≤ P.splitPart) : EntryFrame Q (read d) :=
  ⟨h.raw.fromSplitting hs, separates d, h.coarsen_entries hs⟩

/-- Stability of a signed symmetric form only needs compatibility with its reflection. -/
theorem symmetric_stable (F : FormLie R) (hc : F.c = 1) (hσ : ∀ x, F.σ x = x)
    (hp : ∀ i j, d (F.p j) (F.p i) = d i j) (X : Mat) (hx : X ∈ R.lieAlgebra) :
    transform d X ∈ R.lieAlgebra := by
  apply (F.mem _).mpr
  intro i j
  have h := (F.mem _).mp hx i j
  simp only [hc, Pi.one_apply, Units.val_one, one_mul, mul_one, hσ, add_eq_zero_iff_eq_neg] at h
  simp only [hc, Pi.one_apply, Units.val_one, one_mul, mul_one, hσ, add_eq_zero_iff_eq_neg]
  have aux (t : Bool) : read d (F.p j,F.p i,t) (transform d X) =
      -read d (i,j,t) (transform d X) := by
    rw [read_transform, read_transform, read_eq, read_eq, hp, h, map_neg, mul_neg]
    ring
  have e (t : Bool) := aux t
  simp only [read_eq, hp, ← mul_neg, mul_right_inj' (d i j).ne_zero] at e
  exact RCLike.ext (by simpa using e false) (by simpa using e true)

/-- This also covers split orthogonal flags with a two-dimensional zero block. -/
theorem symmetric_data {lab : Fin N → ℤ} (A : FlagPair R lab) (F : FormLie R)
    (hc : F.c = 1) (hσ : ∀ x, F.σ x = x) (hf : F.FixedAxes) : Data A.pair 1 where
  diagonal H := F.split_diagonal A hf H.property
  stable := symmetric_stable F hc hσ (fun _ _ => rfl)
  dagger := F.dagger
  transpose _ _ := rfl

/-- For noncompact representatives the two orientations may require different weights. -/
theorem Data.exists_weighted (h : Data P 1)
    (hs : ∀ X ∈ R.lieAlgebra, transform d X ∈ R.lieAlgebra) :
    Nonempty (EntryFrame P (read d)) := by
  have he (α : Dual ℝ P.splitPart) :
      ∃ A : Basis (Fin (finrank ℝ (P.rootSpace α))) ℝ (P.rootSpace α),
        SignedEntries (fun a => (read d a).comp (P.rootSpace α).subtype) A := by
    apply SignedEntries.exists_basis (separates d _)
    intro X
    have hx := X.property
    have ht : transform d (X : Mat) ∈ P.rootSpace α := by
      refine P.mem_rootSpace.mpr ⟨hs _ (P.mem_rootSpace.mp hx).1, fun H => ?_⟩
      ext i j
      rw [Matrix.sub_apply, ← (h.diagonal H).diagonal_diag, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.diag_apply, Matrix.diag_apply, Matrix.smul_apply, Algebra.smul_def,
        mul_comm (transform d _ i j), ← sub_mul]
      by_cases hz : (X : Mat) i j = 0
      · rw [support_transform d hz, mul_zero, mul_zero]
      rw [h.weight hx hz]
    exact ⟨⟨_,ht⟩, fun a => read_transform d a _⟩
  choose A hA using he
  refine ⟨⟨⟨A⟩, separates d, ?_⟩⟩
  rintro a ⟨α,l⟩ hl
  have ha := hA α a l hl
  refine ⟨ha.1, ?_⟩
  rintro ⟨β,k⟩ hk
  have nz (X : Mat) (hn : read d a X ≠ 0) : read 1 a X ≠ 0 := by
    rcases a with ⟨i,j,t⟩
    simp only [read_eq, Pi.one_apply, Units.val_one, one_mul, ne_eq] at hn ⊢
    exact fun h0 => hn (by rw [h0, mul_zero])
  have hab : α = β := h.unique_weight (A α l).property (A β k).property (nz _ hl) (nz _ hk)
  subst β
  rw [ha.2 k hk]

variable {p : Equiv.Perm (Fin N)} {c : Fin N → Kˣ}

/-- The weight compensates the absolute multiplier on each matrix entry. -/
def Balanced (d : Fin N → Fin N → ℝˣ) (p : Equiv.Perm (Fin N)) (c : Fin N → Kˣ) : Prop :=
  ∀ i j, (algebraMap ℝ K (d (p i) (p j) : ℝ) * (c i : K)) ^ 2 =
    (algebraMap ℝ K (d i j : ℝ) * (c j : K)) ^ 2

omit [IsModuleTopology ℝ Mat] in
theorem balanced_of_signs (hd : ∀ i j, d (p i) (p j) = d i j)
    (hc : ∀ i, (c i : K) ^ 2 = 1) : Balanced d p c := by
  intro i j
  rw [hd, mul_pow, mul_pow, hc, hc]

theorem Balanced.ad (h : Balanced d p c) {g : G} (hg : R.toUnits g = monomial p c)
    (a : Entry N) : ∃ b, ∀ X : Mat, |read d a (R.ad g X)| = |read d b X| := by
  rcases a with ⟨i,j,t⟩
  obtain ⟨i,rfl⟩ := p.surjective i
  obtain ⟨j,rfl⟩ := p.surjective j
  refine ⟨(i,j,t), fun X => ?_⟩
  have he : R.ad g X * (monomial p c).val = (monomial p c).val * X := by
    rw [← hg, R.ad_apply, mul_assoc _ (↑(R.toUnits g)⁻¹ : Mat), Units.inv_mul, mul_one]
  have e := congrArg (fun A : Mat => A (p i) j) he
  simp only [Matrix.mul_apply, monomial_apply, p.injective.eq_iff, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e
  have hs : ((d (p i) (p j) : ℝ) • R.ad g X (p i) (p j)) ^ 2 =
      ((d i j : ℝ) • X i j) ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (c j).ne_zero)
    rw [Algebra.smul_def, Algebra.smul_def, ← mul_pow, mul_assoc, e, ← mul_assoc,
      mul_pow, h i j, ← mul_pow, mul_right_comm _ (c j : K), mul_pow]
  rw [read_eq, read_eq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hs | hs <;> cases t
  all_goals
    first
    | simpa [RCLike.smul_re] using congrArg (fun x : K => |RCLike.re x|) hs
    | simpa [RCLike.smul_im] using congrArg (fun x : K => |RCLike.im x|) hs

theorem Balanced.moves (h : Balanced d p c) (w : WeylLift P Q)
    (hw : R.toUnits w.rep = monomial p c) : w.MovesEntries (read d) (read d) := h.ad hw

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.MatrixFrame
