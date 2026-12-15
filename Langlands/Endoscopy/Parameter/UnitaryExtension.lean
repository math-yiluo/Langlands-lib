import Langlands.Endoscopy.GLTwist
import Langlands.Endoscopy.Parameter.ParityComparisonStatement
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Extension to the unitary L-group across a subgroup of index two

The algebraic part of Mok, §§2.1–2.2, Lemma 2.2.1, in the coordinates of (2.2.6)–(2.2.8).
-/

noncomputable section
namespace Langlands.Endoscopy.Parameter.UnitaryExtension

open Matrix Shimura.KottwitzDual
universe u
variable {W : Type u} [Group W]

/-- A representative of the nonidentity coset, together with the index condition. -/
structure Lift (H : Subgroup W) where
  index : H.index = 2
  c : W
  outside : c ∉ H

/-- Conjugation by `c⁻¹` and the square `c²` in `H`. -/
def Lift.data {H : Subgroup W} (l : Lift H) : ConjugationData H :=
  letI := Subgroup.normal_of_index_eq_two l.index
  ConjugationData.ofLift H l.c (Subgroup.sq_mem_of_index_two l.index l.c)

/-- Mok (2.1.1) acts trivially on the coefficient field. -/
def theta (N : ℕ) : MulAut (GL (Fin N) ℂ) :=
  glTwist (1 : ℂ ≃ₐ[ℂ] ℂ) N (one_mul _)

/-- The action through the quotient of order two. -/
def action (H : Subgroup W) (i : H.index = 2) (N : ℕ) : W →* MulAut (GL (Fin N) ℂ) := by
  classical
  refine ⟨⟨fun w => if w ∈ H then 1 else theta N, ?_⟩, ?_⟩
  · simp
  · intro x y
    have ht : theta N * theta N = 1 := by
      apply MulEquiv.ext
      intro g
      exact glTwist_glTwist (1 : ℂ ≃ₐ[ℂ] ℂ) N (one_mul _) g
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;>
      simp [Subgroup.mul_mem_iff_of_index_two i, hx, hy, ht]

/-- Weil form of the L-group with an abstract group `W` in the base. -/
abbrev LGroup (H : Subgroup W) (i : H.index = 2) (N : ℕ) :=
  SemidirectProduct (GL (Fin N) ℂ) W (action H i N)

/-- A homomorphic section of projection to `W`. -/
structure Section (H : Subgroup W) (i : H.index = 2) (N : ℕ) where
  hom : W →* LGroup H i N
  proj : ∀ w, (hom w).right = w

variable {H : Subgroup W} {i : H.index = 2} {N : ℕ}

/-- The matrix coordinate is a representation on the kernel of the quotient map. -/
def Section.restrict (s : Section H i N) : H →* GL (Fin N) ℂ where
  toFun h := (s.hom h.val).left
  map_one' := by simp
  map_mul' x y := by
    classical
    simp [s.proj, action]

/-- Relations from `h c = c (c⁻¹ h c)` and the square of the lift. -/
def Relations (l : Lift H) (ρ : H →* GL (Fin N) ℂ) (C : GL (Fin N) ℂ) : Prop :=
  (∀ h, ρ h * C = C * theta N (ρ (l.data.c h))) ∧ C * theta N C = ρ l.data.d

/-- The matrix coordinate on `H` and on `H c`, before checking multiplicativity. -/
def reconstruct (l : Lift H) (ρ : H →* GL (Fin N) ℂ) (C : GL (Fin N) ℂ)
    (w : W) : GL (Fin N) ℂ := by
  classical
  exact if h : w ∈ H then ρ ⟨w, h⟩ else
    ρ ⟨w * l.c⁻¹, by simp [Subgroup.mul_mem_iff_of_index_two l.index, h, l.outside]⟩ * C

/-- Existence of a section with exactly the prescribed restriction. -/
def Extendible (i : H.index = 2) (ρ : H →* GL (Fin N) ℂ) : Prop :=
  ∃ s : Section H i N, s.restrict = ρ

/-- The two relations suffice for existence, and the two coordinates determine every section. -/
def ReconstructionStatement : Prop :=
  ∀ (W : Type u) [Group W] (H : Subgroup W) (l : Lift H) (N : ℕ), 0 < N →
    (∀ (ρ : H →* GL (Fin N) ℂ) (C : GL (Fin N) ℂ), Relations l ρ C ↔
      ∃ s : Section H l.index N, s.restrict = ρ ∧ (s.hom l.c).left = C) ∧
    (∀ (s : Section H l.index N) (w : W),
      (s.hom w).left = reconstruct l s.restrict (s.hom l.c).left w)

/-- At fixed lift matrix `C`, the two relations are precisely Mok's equations for `A = Φ C⁻¹`. -/
def GramStatement : Prop :=
  ∀ (W : Type u) [Group W] (H : Subgroup W) (l : Lift H) (N : ℕ), 0 < N →
    ∀ (ρ : H →* GL (Fin N) ℂ) (C : GL (Fin N) ℂ),
      let A := signedAntidiagonalUnit N ℂ * C⁻¹
      Relations l ρ C ↔
        (∀ h, (ρ (l.data.c h)).valᵀ * A.val * (ρ h).val = A.val) ∧
        A.valᵀ = ((-1 : ℂ) ^ (N - 1)) • (A.val * (ρ l.data.d).val)

/-- Image of ordinary restriction in matrix and bilinear conventions. -/
def ExtensionStatement : Prop :=
  ∀ (W : Type u) [Group W] (H : Subgroup W) (l : Lift H) (N : ℕ), 0 < N →
    ∀ (ρ : H →* GL (Fin N) ℂ),
      (Extendible l.index ρ ↔ HasMatrixParity l.data ρ ((-1 : ℂ) ^ (N - 1))) ∧
      (Extendible l.index ρ ↔ ForUnitary l.data N ρ)

/-- Image on actual representations of restriction followed by twisting by `χ`. -/
def TwistedImageStatement : Prop :=
  ∀ (W : Type u) [Group W] (H : Subgroup W) (l : Lift H) (N : ℕ), 0 < N →
    ∀ (χ : H →* ℂˣ) (κ : ℂ), (κ = 1 ∨ κ = -1) →
      (∀ h, χ (l.data.c h) = (χ h)⁻¹) → (χ l.data.d : ℂ) = κ →
      ∀ (τ : H →* GL (Fin N) ℂ),
        let image := ∃ s : Section H l.index N, characterTwist s.restrict χ = τ
        (image ↔ HasMatrixParity l.data τ (((-1 : ℂ) ^ (N - 1)) * κ)) ∧
        (image ↔ ForUnitary l.data N (characterTwist τ χ⁻¹))

end Langlands.Endoscopy.Parameter.UnitaryExtension
