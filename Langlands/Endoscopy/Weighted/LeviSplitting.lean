import Langlands.LinearAlgebra.GMFamilySplittingMeasures
import Langlands.LinearAlgebra.GMFamilyCentralSlice
import Mathlib.GroupTheory.Index

/-! # Relative Levi determinants and removal of places -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GMFamily Classical
open scoped RealInnerProductSpace

universe u v w

/-- A nontrivial ordered decomposition of a set of places. The second part is removed. -/
structure PlacePartition (Place : Type w) where
  keep : Set Place
  remove : Set Place
  disjoint : Disjoint keep remove
  keep_nonempty : keep.Nonempty
  remove_nonempty : remove.Nonempty

def PlacePartition.whole {Place : Type w} (P : PlacePartition Place) : Set Place :=
  P.keep ∪ P.remove

/-- A splitting formula at every intermediate Levi, with zero coefficients outside the interval. -/
def SplitsOn {Place : Type w} {ι : Type u} [Fintype ι]
    (P : PlacePartition Place) (k : ι → ι → ι → ℝ) (J : Set Place → ι → ℂ) : Prop :=
  ∀ L, J P.whole L = ∑ A, ∑ B, (k L A B : ℂ) * J P.keep A * J P.remove B

/-- In the row at `L`, only `(L, M)` uses the retained value at `L` itself. -/
def IsTriangularSplitting {ι : Type u} [PartialOrder ι] [OrderBot ι]
    (k : ι → ι → ι → ℝ) : Prop :=
  (∀ L, k L L ⊥ = 1) ∧ ∀ L A B, k L A B ≠ 0 → A < L ∨ (A = L ∧ B = ⊥)

/-- The flats `𝔞_L` in a common Euclidean space for a poset of Levis with bottom `M`. -/
structure LeviSpaces (ι : Type u) [PartialOrder ι] (E : Type v) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  flat : ι → Submodule ℝ E
  antitone : Antitone flat
  injective : Function.Injective flat

namespace LeviSpaces

variable {ι : Type u} [PartialOrder ι] [OrderBot ι] {E : Type v} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (D : LeviSpaces ι E)

/-- `𝔞_M^L` with the induced Euclidean measure. -/
def relative (L : ι) : Submodule ℝ E := D.flat ⊥ ⊓ (D.flat L)ᗮ

omit [FiniteDimensional ℝ E] in
theorem relative_mono : Monotone D.relative :=
  fun _ _ h => inf_le_inf_left _ (Submodule.orthogonal_le (D.antitone h))

omit [FiniteDimensional ℝ E] in
@[simp] theorem relative_bot : D.relative ⊥ = ⊥ := Submodule.inf_orthogonal_eq_bot _

theorem eq_bot_of_relative_eq_bot {L : ι} (h : D.relative L = ⊥) : L = ⊥ := by
  apply D.injective
  have hs := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (D.antitone (bot_le : ⊥ ≤ L))
  rw [inf_comm, ← relative, h, sup_bot_eq] at hs
  exact hs

/-- Definition 16.7, extended by zero outside `M ≤ A,B ≤ L`. -/
def d (L A B : ι) : ℝ :=
  if A ≤ L ∧ B ≤ L then measureFactor (D.relative A) (D.relative B) (D.relative L) else 0

theorem d_ne_zero_iff (L A B : ι) :
    D.d L A B ≠ 0 ↔ A ≤ L ∧ B ≤ L ∧ Disjoint (D.relative A) (D.relative B) ∧
      D.relative A ⊔ D.relative B = D.relative L := by
  unfold d
  split_ifs with h
  · rw [measureFactor_ne_zero_iff (D.relative_mono h.1) (D.relative_mono h.2)]
    simp only [h.1, h.2, true_and]
  · simp [← and_assoc, h]

/-- The two internal basis volumes multiply with the Euclidean Jacobian of addition. -/
theorem d_mul_volumes {L A B : ι} (h : D.d L A B ≠ 0)
    {I J : Type*} [Fintype I] [Fintype J] (u : Module.Basis I ℝ (D.relative A))
    (v : Module.Basis J ℝ (D.relative B)) :
    gramVolume (Sum.elim (fun i => (u i : E)) (fun j => (v j : E))) =
      D.d L A B * gramVolume u * gramVolume v := by
  obtain ⟨ha,hb,hd,hs⟩ := (D.d_ne_zero_iff L A B).mp h
  rw [d, ite_eq_left ⟨ha,hb⟩]
  apply gramVolume_sum_eq_measureFactor
  have he := Submodule.finrank_sup_add_finrank_inf_eq (D.relative A) (D.relative B)
  rw [hs, hd.eq_bot, finrank_bot, add_zero] at he
  exact he.symm

/-- Includes both endpoint decompositions and orthogonal proper pairs. -/
theorem d_of_orthogonal {L A B : ι} (h : D.d L A B ≠ 0)
    (ho : D.relative B ≤ (D.relative A)ᗮ) : D.d L A B = 1 := by
  let u := (stdOrthonormalBasis ℝ (D.relative A)).toBasis
  let v := (stdOrthonormalBasis ℝ (D.relative B)).toBasis
  have hv := D.d_mul_volumes h u v
  rw [gramVolume_sumElim_of_orthogonal _ _ (fun i j => ho (v j).property _ (u i).property),
    gramVolume_subtype, gramVolume_subtype] at hv
  have hu := (gramVolume_ne_zero_iff _).mpr u.linearIndependent
  have hw := (gramVolume_ne_zero_iff _).mpr v.linearIndependent
  exact mul_right_cancel₀ hu (mul_right_cancel₀ hw (by simpa only [one_mul] using hv.symm))

@[simp] theorem d_self_bot (L : ι) : D.d L L ⊥ = 1 := by
  apply D.d_of_orthogonal
  · simp [d_ne_zero_iff]
  · simp

@[simp] theorem d_bot_self (L : ι) : D.d L ⊥ L = 1 := by
  apply D.d_of_orthogonal
  · simp [d_ne_zero_iff]
  · simp

theorem d_triangular : IsTriangularSplitting D.d := by
  refine ⟨D.d_self_bot, fun L A B h => ?_⟩
  obtain ⟨ha,hb,hd,_⟩ := (D.d_ne_zero_iff L A B).mp h
  rcases ha.eq_or_lt with rfl | hlt
  · exact Or.inr ⟨rfl, D.eq_bot_of_relative_eq_bot
      (by simpa only [inf_eq_right.mpr (D.relative_mono hb)] using hd.eq_bot)⟩
  · exact Or.inl hlt

variable {T : Type*} [CommGroup T]

/-- Equation (16.2.3). `Z L` is the full fixed dual center in the common dual torus. -/
def e (Z : ι → Subgroup T) (L A B : ι) : ℝ :=
  D.d L A B / ((Z L).relIndex (Z A ⊓ Z B) : ℝ)

theorem e_triangular {Z : ι → Subgroup T} (hZ : Antitone Z) :
    IsTriangularSplitting (D.e Z) := by
  constructor
  · intro L
    simp [e, inf_eq_left.mpr (hZ (bot_le : ⊥ ≤ L))]
  · intro L A B h
    exact D.d_triangular.2 L A B (fun he => h (by simp [e, he]))

end LeviSpaces

/-- The finite induction common to Lemmas 16.15 and 17.17, with the coefficient
comparison of Lemma 17.18 as a separate hypothesis for the paired application. -/
def PeelingStatement : Prop :=
  ∀ {Place : Type w} {ι : Type u} [Fintype ι] [PartialOrder ι] [OrderBot ι]
    (P : PlacePartition Place) (k₁ k₂ : ι → ι → ι → ℝ) (c : ι → ℚ)
    (J S : Set Place → ι → ℂ),
    IsTriangularSplitting k₁ → IsTriangularSplitting k₂ →
    (∀ L A B, k₁ L A B * (c A : ℝ) * (c B : ℝ) = (c L : ℝ) * k₂ L A B) →
    SplitsOn P k₁ J → SplitsOn P k₂ S →
    (∀ L, J P.whole L = (c L : ℂ) * S P.whole L) →
    (∀ L, J P.remove L = (c L : ℂ) * S P.remove L) →
    J P.remove ⊥ ≠ 0 → ∀ L, J P.keep L = (c L : ℂ) * S P.keep L

end Langlands.Endoscopy.Weighted
