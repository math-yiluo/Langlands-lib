import Langlands.Endoscopy.GenericIntertwining.RationalSigns
import Langlands.GroupScheme.SymplecticMatrix.Roots
import Langlands.GroupScheme.OrthogonalMatrix.TypeD
import Langlands.GroupScheme.OddOrthogonalMatrix.Roots

/-! # Block cocharacters of the split symplectic and orthogonal matrix groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.BlockWeights

open InversionProduct SignedPermutation ClassicalTable RationalWeyl

universe u

set_option maxHeartbeats 900000

variable {m : ℕ}

/-- The torus exponent at a hyperbolic index. The residual group has exponent zero. -/
def exponent (d : BlockWeights m) (w : SignedPermutation m) : Option (Index m) → ℤ
  | none => 0
  | some (i, b) => if b then -d.value w (.inr i) else d.value w (.inr i)

private def Entry (f : BlockWeights m → SignedPermutation m → ℤ) : Prop :=
  (∀ d w, f d w = 0) ∨ ∃ i : Fin m, ∃ a : ℤ, (a = 1 ∨ a = -1) ∧
    ∀ d w, f d w = a * d.value w (.inr i)

private def Form (f : BlockWeights m → SignedPermutation m → ℤ) : Prop :=
  (∀ d w, f d w = 0) ∨ ∃ j : Root m, ∃ c : ℤ, ∀ d w, f d w = c * d.value w j

private theorem Entry.form {f : BlockWeights m → SignedPermutation m → ℤ} (hf : Entry f) :
    Form f := by
  rcases hf with h | ⟨i, a, -, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨.inr i, a, h⟩

private theorem Form.neg {f : BlockWeights m → SignedPermutation m → ℤ} (hf : Form f) :
    Form (fun d w => -f d w) := by
  rcases hf with h | ⟨j, c, h⟩
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨j, -c, by simp [h]⟩

private theorem ordered (i j : Fin m) (h : i < j) (a b : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    Form (fun d w => a * d.value w (.inr i) - b * d.value w (.inr j)) := by
  let p : ↥(pairs m) := ⟨(i, j), mem_pairs.mpr h⟩
  refine Or.inr ⟨.inl (p, decide (a ≠ b)), a, ?_⟩
  intro d w
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    cases ei : w.neg i <;> cases ej : w.neg j <;> simp [value, p, ei, ej] <;> ring

private theorem Entry.sub {f g : BlockWeights m → SignedPermutation m → ℤ}
    (hf : Entry f) (hg : Entry g) : Form (fun d w => f d w - g d w) := by
  rcases hf with hf | ⟨i, a, ha, hf⟩
  · simpa only [hf, zero_sub] using hg.form.neg
  rcases hg with hg | ⟨j, b, hb, hg⟩
  · exact Or.inr ⟨.inr i, a, by simp [hg, hf]⟩
  simp only [hf, hg]
  rcases lt_trichotomy i j with h | rfl | h
  · exact ordered i j h a b ha hb
  · exact Or.inr ⟨.inr i, a - b, fun d w => (sub_mul _ _ _).symm⟩
  · simpa only [neg_sub] using (ordered j i h b a hb ha).neg

variable (k : Type u) [Field k] {l : Type} [Fintype l] [DecidableEq l]
    (f : l → Option (Index m))

local notation "T" => splitTorus.commGroupScheme (Spec (CommRingCat.of k)) (ULift l)

/-- Signed integral block exponents on the diagonal split torus. -/
def diagonal (d : BlockWeights m) (w : SignedPermutation m) : cocharacterLattice T :=
  (GeneralLinear.cocharacterCoordEquiv l k).symm (fun x => d.exponent w (f x))

omit [Fintype l] [DecidableEq l] in
private theorem entry (x : l ⊕ l) :
    Entry (fun d w => OrthogonalMatrix.sgn x * d.exponent w (f (OrthogonalMatrix.index x))) := by
  rcases x with x | x <;> rcases h : f x with _ | ⟨j, b⟩
  · exact Or.inl (by simp [OrthogonalMatrix.index, h, exponent])
  · cases b
    · exact Or.inr ⟨j, 1, Or.inl rfl, by simp [OrthogonalMatrix.index, h, exponent]⟩
    · exact Or.inr ⟨j, -1, Or.inr rfl, by simp [OrthogonalMatrix.index, h, exponent]⟩
  · exact Or.inl (by simp [OrthogonalMatrix.index, h, exponent])
  · cases b
    · exact Or.inr ⟨j, -1, Or.inr rfl, by simp [OrthogonalMatrix.index, h, exponent]⟩
    · exact Or.inr ⟨j, 1, Or.inl rfl, by simp [OrthogonalMatrix.index, h, exponent]⟩

private theorem single (α : characterLattice T) (x : l ⊕ l)
    (h : GeneralLinear.characterCoordEquiv l k α = SymplecticMatrix.weightCoord l x) :
    Form (fun d w => latticePairing T α (diagonal k f d w)) := by
  simp only [GeneralLinear.latticePairing_coord, diagonal, LinearEquiv.apply_symm_apply,
    h, OrthogonalMatrix.sum_weightCoord_mul]
  exact (entry f x).form

private theorem difference (α : characterLattice T) (x y : l ⊕ l)
    (h : GeneralLinear.characterCoordEquiv l k α =
      SymplecticMatrix.weightCoord l x - SymplecticMatrix.weightCoord l y) :
    Form (fun d w => latticePairing T α (diagonal k f d w)) := by
  simp only [GeneralLinear.latticePairing_coord, diagonal, LinearEquiv.apply_symm_apply,
    h, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, OrthogonalMatrix.sum_weightCoord_mul]
  exact (entry f x).sub (entry f y)

variable (d₀ d₁ d₂ : BlockWeights m) (v σ : SignedPermutation m)

private theorem Form.pattern {g : BlockWeights m → SignedPermutation m → ℤ} (h : Form g) :
    Pattern d₀ d₁ d₂ v σ (g d₀ (initial m)) (g d₁ v) (g d₂ σ) := by
  rcases h with h | ⟨j, c, h⟩
  · exact Or.inl ⟨h _ _, h _ _, h _ _⟩
  · exact Or.inr ⟨j, c, h _ _, h _ _, h _ _⟩

theorem symplectic : BlockPairings (SymplecticMatrix.diagonalTorus l (CommRingCat.of k))
    (diagonal k f d₀ (initial m)) (diagonal k f d₁ v) (diagonal k f d₂ σ) d₀ d₁ d₂ v σ := by
  intro α hα
  obtain ⟨x, y, h⟩ := SymplecticMatrix.exists_coord_of_mem_roots hα
  exact (difference k f α x y h).pattern d₀ d₁ d₂ v σ

theorem evenOrthogonal : BlockPairings (OrthogonalMatrix.identityTorus l k)
    (diagonal k f d₀ (initial m)) (diagonal k f d₁ v) (diagonal k f d₂ σ) d₀ d₁ d₂ v σ := by
  intro α hα
  rw [relativeRoots_eq_roots, OrthogonalMatrix.roots_identityTorus] at hα
  obtain ⟨x, y, -, h⟩ := (OrthogonalMatrix.mem_roots_iff _).mp hα
  exact (difference k f α x y h).pattern d₀ d₁ d₂ v σ

theorem oddOrthogonal : BlockPairings (OddOrthogonalMatrix.identityTorus l k)
    (diagonal k f d₀ (initial m)) (diagonal k f d₁ v) (diagonal k f d₂ σ) d₀ d₁ d₂ v σ := by
  intro α hα
  rw [relativeRoots_eq_roots, OddOrthogonalMatrix.roots_identityTorus] at hα
  rcases (OddOrthogonalMatrix.mem_roots_iff _).mp hα with ⟨x, h⟩ | ⟨x, y, -, h⟩
  · exact (single k f α x h).pattern d₀ d₁ d₂ v σ
  · exact (difference k f α x y h).pattern d₀ d₁ d₂ v σ

end Langlands.Endoscopy.GenericIntertwining.BlockWeights
