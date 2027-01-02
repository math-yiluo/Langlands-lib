import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexRootGroups
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayEntry
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryRays
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitShape

/-! # Root homomorphisms for a full split linear Levi -/
noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.RootModel

open Langlands.RealReductive Langlands.Shimura Langlands.GroupScheme.SplitExistence
open Langlands.LinearLieGroup ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar
open ClassicalForm ClassicalForm.LinearSL2 SmoothModel SmoothModel.Wall
open scoped _root_.Matrix Classical Pointwise
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] linearTopology

variable {n : ℕ} {K : Type} [RCLike K]

/-- Positive coroot homomorphisms over the defining field, with both
triangular images, compact compatibility and the diagonal formula. -/
def FieldRootGroups {κ : Kind} [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
    {S : ParabolicPair R} {L : Levi κ n} (J : RootModel L S) : Prop :=
  ∀ α ∈ positive κ n, ∃ ι : SL2.G K →ₜ* G,
    RootImages ι.toMonoidHom (S.rayExp (J.absoluteRay α)) (S.rayExp (-J.absoluteRay α)) ∧
    (∀ k : SL2.G K, k.valᴴ * k.val = 1 → ι k ∈ R.maximalCompact) ∧
    ∀ z : Kˣ, (R.toUnits (ι (sl2Diag z))).val = torus κ K α z

theorem FieldRootGroups.complex {κ : Kind} [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) ℂ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) ℂ) G}
    {S : ParabolicPair R} {L : Levi κ n} {J : RootModel L S} (q : J.FieldRootGroups) :
    J.ComplexRootGroups := q

section Linear

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  {S : ParabolicPair R} {L : Levi .linear n} (J : RootModel L S)
  (hL : L.Standard) (h : L.splitCenter = ⊤) (hu : R.toUnits = MonoidHom.id _)
  (hd : R.dagger = AlgebraInvolution.ofStar) {i j : Fin n}

include hL h in
theorem linear_ray_single (hij : i < j) {X : Matrix (Fin n) (Fin n) K}
    (hx : X ∈ S.raySpace (J.absoluteRay (axis i - axis j))) : X = Matrix.single i j (X i j) := by
  have ha : axis i - axis j ∈ positive .linear n ∪ -positive .linear n :=
    Finset.mem_union_left _ (Coroot.positive_iff.mpr (Or.inl ⟨i, j, hij, rfl⟩))
  have hpos {a b : Fin n} (hn : X a b ≠ 0) (y : Lattice n) : y j < y i ↔ y b < y a := by
    simpa only [linear_exponent, axis, sub_dotProduct, single_dotProduct, one_mul, sub_pos] using
      J.ray_entry_pos hL h ha hx hn y
  ext a b
  by_cases hai : a = i
  · subst a
    by_cases hbj : b = j
    · subst b
      simp
    rw [Matrix.single_apply_of_col_ne i i (Ne.symm hbj)]
    by_contra hn
    have hp := (hpos hn (-axis j)).mp (by simp [axis, hij.ne])
    simp [axis, hbj, hij.ne] at hp
  rw [Matrix.single_apply_of_row_ne (Ne.symm hai)]
  by_contra hn
  have hp := (hpos hn (axis i)).mp (by simp [axis, hij.ne'])
  by_cases hbi : b = i <;> simp [axis, hai, hbi] at hp

include hL h hu in
def linearCoordinate (hij : i < j) :
    RayCoordinate S (J.absoluteRay (axis i - axis j)) (embed hij.ne) where
  read := Matrix.entryLinearMap K K i j
  detects X hx hz := by
    change X i j = 0 at hz
    rw [J.linear_ray_single hL h hij hx, hz, Matrix.single_zero]
  upper z := by
    rw [hu, MonoidHom.id_apply, embed_upper]
    simp [hij.ne]
  exponential X hx := by
    rw [hu, MonoidHom.id_apply, embed_upper]
    exact ((congrArg NormedSpace.exp (J.linear_ray_single hL h hij hx)).trans
      (FlagPair.exp_single hij.ne _)).symm

include hL h hu hd in
theorem linear_groups : J.FieldRootGroups := by
  intro α ha
  have hr : J.absoluteRay α ∈ S.rootDirections.roots :=
    ⟨_, (J.absoluteRoot hL h (Finset.mem_union_left _ ha)).1, rfl⟩
  obtain ⟨i, j, hij, rfl⟩ : ∃ i j : Fin n, i < j ∧ axis i - axis j = α := by
    simpa using Coroot.positive_iff.mp ha
  refine ⟨embed hij.ne, (J.linearCoordinate hL h hu hij).images hr
    (fun _ _ _ => ArchimedeanGLFactor.mem_glLie R hu _) ?_, fun k hk => ?_, fun z => ?_⟩
  · intro z
    rw [hu, hd, MonoidHom.id_apply, MonoidHom.id_apply, embed_upper, embed_lower]
    change (1 + Matrix.single i j z)ᴴ = _
    simp
  · apply (R.mem_maximalCompact_iff_dagger_mul_self _).mpr
    rw [hu, hd]
    exact embed_unitary hij.ne k hk
  · rw [hu]
    change (embed hij.ne (sl2Diag z)).val = torus .linear K (axis i - axis j) z
    rw [embed_diag, torus]
    congr 1
    funext a
    change Fin n at a
    rw [linear_exponent]
    by_cases hi : a = i
    · subst a
      simp [axis, hij.ne]
    by_cases hj : a = j
    · subst a
      simp [axis, hij.ne', Units.val_inv_eq_inv_val]
    simp [axis, hi, hj]

end Linear

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) ℂ)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) ℂ) (GeneralLinear n ℂ)}
  {S : ParabolicPair R} {L : Levi .linear n} (J : RootModel L S)
  {F : Frame .linear n ℂ (GeneralLinear n ℂ)}

theorem linear_planes (hL : L.Standard) (h : L.splitCenter = ⊤)
    (hu : R.toUnits = MonoidHom.id _) (hd : R.dagger = AlgebraInvolution.ofStar)
    (hf : ∀ g, F.read g = g.val) : ∃ B : RootBases S, B.CartanPaired ∧ J.ComplexPlanes F B := by
  have hg (y : Lattice n) : L.galois.act y = y :=
    (show y ∈ L.splitCenter by rw [h]; trivial).1
  exact (J.linear_groups hL h hu hd).complex.exists_planes hL h
    (SplitShape.linear hu hd J.level hg) (fun e => by cases e) (by rw [hu]; exact hf)

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.RootModel
