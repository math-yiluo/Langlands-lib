import Langlands.Endoscopy.Archimedean.PaleyWienerSpace

/-! # Change of basis on elliptic Paley–Wiener spaces -/

noncomputable section
open scoped NNReal

namespace Langlands.Endoscopy.Archimedean.PW

/-- A matrix given by uniformly finite rows. The selected columns of each row
have the same dimension and size as the row index. -/
structure Rows {I J : Type*} (P : Data I) (Q : Data J) where
  row : J → Finset I
  coeff : J → I → ℂ
  dim_eq : ∀ j, ∀ i ∈ row j, P.dim i = Q.dim j
  size_eq : ∀ j, ∀ i ∈ row j, P.size i = Q.size j
  width : ℕ
  bound : ℝ≥0
  card_le : ∀ j, (row j).card ≤ width
  norm_le : ∀ j, ∀ i ∈ row j, ‖coeff j i‖ ≤ bound

namespace Rows

variable {I J : Type*} {P : Data I} {Q : Data J} (A : Rows P Q)

/-- Identify the parameter spaces by equality of their chosen dimensions. -/
def transport {m n : ℕ} (h : m = n) : (Parameter m → ℂ) →ₗ[ℂ] (Parameter n → ℂ) :=
  h ▸ LinearMap.id (R := ℂ) (M := Parameter m → ℂ)

/-- Apply the matrix to the entire collection of unrestricted functions. -/
def raw : P.Family →ₗ[ℂ] Q.Family where
  toFun f j := ∑ i : A.row j, A.coeff j i • transport (A.dim_eq j i i.property) (f i)
  map_add' f g := by
    funext j
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext j
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The fixed-radius conclusion includes the uniform estimate in every degree. -/
def ActsOnStage (r : Radius) : Prop :=
  ∃ L : P.Stage r →L[ℂ] Q.Stage r, ∀ f,
    Q.readStage r (L f) = A.raw (P.readStage r f) ∧
    ∀ N, Q.seminorms r Set.univ N (L f) ≤
      (A.width : ℝ) * A.bound * P.seminorms r Set.univ N f

end Rows

/-- The analytic change of basis in MW IV.1.5, at a fixed Levi. -/
def PaleyWienerChangeStatement : Prop :=
  ∀ {I J : Type*} (P : Data I) (Q : Data J) (A : Rows P Q) (B : Rows Q P),
    Function.LeftInverse B.raw A.raw → Function.RightInverse B.raw A.raw →
    (∀ r, A.ActsOnStage r ∧ B.ActsOnStage r) ∧
    ∃ e : P.Space ≃L[ℂ] Q.Space, (∀ f, Q.read (e f) = A.raw (P.read f)) ∧
      (∀ g, P.read (e.symm g) = B.raw (Q.read g))

end Langlands.Endoscopy.Archimedean.PW
