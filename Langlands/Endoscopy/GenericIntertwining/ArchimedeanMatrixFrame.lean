import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryBasis
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalLevi
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFieldQuotient

/-! # Root frames from independent matrix entries -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm
open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup SmoothModel Module
open scoped _root_.Matrix
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace MatrixFrame

variable {N : ℕ} {K : Type*} [RCLike K]
local notation "Mat" => Matrix (Fin N) (Fin N) K

abbrev Entry (N : ℕ) := Fin N × Fin N × Bool

/-- The two real entries of a scalar, with an optional weight for the field measure. -/
def read (d : Fin N → Fin N → ℝˣ) (a : Entry N) : Dual ℝ Mat where
  toFun X := (d a.1 a.2.1 : ℝ) * (if a.2.2 then RCLike.im else RCLike.re) (X a.1 a.2.1)
  map_add' X Y := by simp only [Matrix.add_apply, map_add, mul_add]
  map_smul' r X := by
    rcases a with ⟨i,j,_ | _⟩ <;>
      simp [RCLike.smul_re, RCLike.smul_im, mul_left_comm]

theorem read_eq (d : Fin N → Fin N → ℝˣ) (i j : Fin N) (t : Bool) (X : Mat) :
    read d (i,j,t) X = (d i j : ℝ) * (if t then RCLike.im else RCLike.re) (X i j) := rfl

theorem separates (d : Fin N → Fin N → ℝˣ) (V : Submodule ℝ Mat) (x : V)
    (h : ∀ a, (read d a).comp V.subtype x = 0) : x = 0 := by
  apply Subtype.ext
  ext i j
  have h' (t : Bool) := (mul_eq_zero.mp (show (d i j : ℝ) *
    (if t then RCLike.im else RCLike.re) ((x : Mat) i j) = 0 from h (i,j,t))).resolve_left
      (d i j).ne_zero
  exact RCLike.ext (by simpa using h' false) (by simpa using h' true)

open RCLike in
private def cube (x : K) : K := ((re x ^ 3 : ℝ) : K) + ((im x ^ 3 : ℝ) : K) * I

private theorem re_cube (x : K) : RCLike.re (cube x) = RCLike.re x ^ 3 := by
  simp [cube]

private theorem im_cube (x : K) : RCLike.im (cube x) = RCLike.im x ^ 3 := by
  simp only [cube, map_add, RCLike.ofReal_im, zero_add, RCLike.im_ofReal_mul]
  rw [pow_succ, mul_assoc, RCLike.I_im]

private theorem cube_neg (x : K) : cube (-x) = -cube x := by
  apply RCLike.ext <;> simp [re_cube, im_cube] <;> ring

private theorem cube_star (x : K) : cube (star x) = star (cube x) := by
  apply RCLike.ext <;> simp [RCLike.star_def, re_cube, im_cube]
  ring

/-- The transform cubes the two *weighted* real coordinates separately. -/
def transform (d : Fin N → Fin N → ℝˣ) (X : Mat) : Mat :=
  Matrix.of fun i j => ((d i j : ℝ) ^ 2) • cube (X i j)

theorem read_transform (d : Fin N → Fin N → ℝˣ) (a : Entry N) (X : Mat) :
    read d a (transform d X) = read d a X ^ 3 := by
  rcases a with ⟨i,j,_ | _⟩ <;>
    simp [read_eq, transform, RCLike.smul_re, RCLike.smul_im, re_cube, im_cube] <;> ring

theorem support_transform (d : Fin N → Fin N → ℝˣ) {X : Mat} {i j : Fin N}
    (h : X i j = 0) : transform d X i j = 0 := by
  simp [transform, h, cube]

variable [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G} {P : ParabolicPair R}

/-- The split part is diagonal, and the Lie equations are preserved by the entry transform. -/
structure Data (P : ParabolicPair R) (d : Fin N → Fin N → ℝˣ) : Prop where
  diagonal : ∀ H : P.splitPart, Matrix.IsDiag (H : Mat)
  stable : ∀ X ∈ R.lieAlgebra, transform d X ∈ R.lieAlgebra
  dagger : R.dagger = AlgebraInvolution.ofStar
  transpose : ∀ i j, d i j = d j i

variable {d : Fin N → Fin N → ℝˣ}

/-- The signed equations of an isometry group imply stability entry by entry. -/
theorem of_form {lab : Fin N → ℤ} (Q : FlagPair R lab) (hs : Q.HasScalarSplit) (F : FormLie R)
    (hc : ∀ i, (F.c i : K) = 1 ∨ (F.c i : K) = -1)
    (hσ : (∀ x, F.σ x = x) ∨ (∀ x, F.σ x = star x))
    (ht : ∀ i j, d i j = d j i) (hp : ∀ i j, d (F.p j) (F.p i) = d i j) : Data Q.pair d where
  diagonal H := (hs _ H.property).1
  dagger := F.dagger
  transpose := ht
  stable X hX := by
    have hmul (i : Fin N) (x : K) : cube ((F.c i : K) * x) = (F.c i : K) * cube x := by
      rcases hc i with h | h <;> simp [h, cube_neg]
    have hσ' (x : K) : cube (F.σ x) = F.σ (cube x) := by
      rcases hσ with h | h <;> rw [h, h]
      exact cube_star x
    apply (F.mem _).mpr
    intro i j
    have h := (F.mem _).mp hX i j
    rw [mul_comm _ (F.c j : K), add_eq_zero_iff_eq_neg] at h
    have he := congrArg cube h
    rw [hmul, hσ', cube_neg, hmul] at he
    have hsm (r : ℝ) (x : K) : F.σ (r • x) = r • F.σ x := F.σ.toLinearMap.map_smul r x
    simp only [transform, Matrix.of_apply, hp, hsm, smul_mul_assoc, mul_smul_comm,
      ← smul_add]
    rw [mul_comm _ (F.c j : K), he, neg_add_cancel, smul_zero]

theorem of_linear {R : RealReductiveGroup Mat (GeneralLinear N K)} {lab : Fin N → ℤ}
    (Q : FlagPair R lab) (hu : R.toUnits = MonoidHom.id _) (hd : R.dagger = AlgebraInvolution.ofStar)
    (ht : ∀ i j, d i j = d j i) : Data Q.pair d where
  diagonal H := (Q.scalar_linear hu _ H.property).1
  dagger := hd
  transpose := ht
  stable X _ := by
    let := moduleNormedRing Mat
    let := moduleNormedAlgebra Mat
    let := moduleNormedRing_completeSpace Mat
    rw [RealReductiveGroup.mem_lieAlgebra]
    intro t
    rw [hu]
    exact ⟨expUnit Mat (t • transform d X), rfl⟩

namespace Data

variable (h : Data P d)
include h

/-- Any nonzero entry specifies the weight on every split direction. -/
theorem weight {α : Dual ℝ P.splitPart} {X : Mat} (hx : X ∈ P.rootSpace α)
    {i j : Fin N} (hij : X i j ≠ 0) (H : P.splitPart) :
    (H : Mat) i i - (H : Mat) j j = algebraMap ℝ K (α H) := by
  have he := congrArg (fun M : Mat => M i j) ((P.mem_rootSpace.mp hx).2 H)
  rw [Matrix.sub_apply, ← (h.diagonal H).diagonal_diag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diag_apply, Matrix.diag_apply, Matrix.smul_apply, Algebra.smul_def, mul_comm (X i j),
    ← sub_mul] at he
  exact mul_right_cancel₀ hij he

theorem root_transform {α : Dual ℝ P.splitPart} {X : Mat} (hx : X ∈ P.rootSpace α) :
    transform d X ∈ P.rootSpace α := by
  refine P.mem_rootSpace.mpr ⟨h.stable _ (P.mem_rootSpace.mp hx).1, fun H => ?_⟩
  ext i j
  rw [Matrix.sub_apply, ← (h.diagonal H).diagonal_diag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diag_apply, Matrix.diag_apply, Matrix.smul_apply, Algebra.smul_def,
    mul_comm (transform d X i j), ← sub_mul]
  by_cases hz : X i j = 0
  · rw [support_transform d hz, mul_zero, mul_zero]
  rw [h.weight hx hz]

theorem exists_root_basis (α : Dual ℝ P.splitPart) :
    ∃ A : Basis (Fin (finrank ℝ (P.rootSpace α))) ℝ (P.rootSpace α),
      SignedEntries (fun a => (read d a).comp (P.rootSpace α).subtype) A := by
  apply SignedEntries.exists_basis (separates d _)
  intro X
  exact ⟨⟨_, h.root_transform X.property⟩, fun a => read_transform d a _⟩

/-- Independent coordinates on every weight space, including the zero space. -/
def raw : RootBases P where
  basis α := (h.exists_root_basis α).choose

theorem raw_entries (α : Dual ℝ P.splitPart) :
    SignedEntries (fun a => (read d a).comp (P.rootSpace α).subtype) (h.raw.basis α) :=
  (h.exists_root_basis α).choose_spec

theorem paired_entries (α : Dual ℝ P.splitPart) :
    SignedEntries (fun a => (read d a).comp (P.rootSpace α).subtype) (h.raw.paired.basis α) := by
  by_cases hn : α P.regularElement < 0
  · simp only [RootBases.paired, ite_eq_left hn, Basis.coe_reindex]
    apply SignedEntries.comp _ (Equiv.injective _)
    apply (h.raw_entries (-α)).of_abs
    rintro ⟨i,j,t⟩
    refine ⟨(j,i,t), fun l => ?_⟩
    let X : Mat := h.raw.basis (-α) l
    change |read d (i,j,t) (-R.dagger X)| = |read d (j,i,t) X|
    rw [h.dagger]
    change |read d (i,j,t) (-Xᴴ)| = _
    rw [read_eq, read_eq, h.transpose i j, Matrix.neg_apply, Matrix.conjTranspose_apply]
    cases t <;> simp [RCLike.star_def, abs_mul]
  · simpa only [RootBases.paired, ite_eq_right hn] using h.raw_entries α

theorem unique_weight {α β : Dual ℝ P.splitPart} {X Y : Mat} (hx : X ∈ P.rootSpace α)
    (hy : Y ∈ P.rootSpace β) {a : Entry N} (ha : read d a X ≠ 0) (hb : read d a Y ≠ 0) :
    α = β := by
  rcases a with ⟨i,j,t⟩
  have aux (Z : Mat) (hz : read d (i,j,t) Z ≠ 0) : Z i j ≠ 0 := by
    intro he
    apply hz
    rw [read_eq, he, map_zero, mul_zero]
  ext H
  apply (algebraMap ℝ K).injective
  exact (h.weight hx (aux X ha) H).symm.trans (h.weight hy (aux Y hb) H)

/-- The signed coordinates are disjoint across different weights as well. -/
theorem entries : SignedEntries (read d) h.raw.paired.vector := by
  rintro a ⟨α,l⟩ hl
  have he := h.paired_entries α a l hl
  refine ⟨he.1, ?_⟩
  rintro ⟨β,k⟩ hk
  have hab : α = β := h.unique_weight (h.raw.paired.basis α l).property
    (h.raw.paired.basis β k).property (a := a) hl hk
  subst β
  rw [he.2 k hk]

theorem coarsen_entries {S : ParabolicPair R} (hs : S.splitPart ≤ P.splitPart) :
    SignedEntries (read d) (h.raw.fromSplitting hs).vector := by
  choose f hf he using h.raw.paired.vector_coarsen hs
  have hi : Function.Injective f := by
    intro x y hxy
    apply (h.raw.fromSplitting hs).independent.injective
    exact (he x).symm.trans ((congrArg h.raw.paired.vector hxy).trans (he y))
  exact (show (h.raw.fromSplitting hs).vector = h.raw.paired.vector ∘ f from
    funext fun i => (he i).symm) ▸ h.entries.comp hi

end Data
end MatrixFrame
end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
