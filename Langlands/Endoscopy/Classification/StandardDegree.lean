import Langlands.Endoscopy.Parameter.ConjugateDuality
import Langlands.Endoscopy.Parameter.LocalGL

/-! # Standard degree and classical parameters at a finite place -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind

universe u

/-- `Q` labels quadratic field extensions. `none` denotes the split even form. -/
inductive Index (Q : Type u)
  | oddSO (n : ℕ)
  | sp (n : ℕ)
  | evenO (n : ℕ) (η : Option Q) (valid : n = 0 → η = none)
  | unitary (E : Q) (n : ℕ)

namespace Index
variable {Q : Type u}

def splitEven (n : ℕ) : Index Q := .evenO n none (fun _ => rfl)

/-- Dimension of the standard representation of the dual of the identity component. -/
def degree : Index Q → ℕ
  | .oddSO n | .evenO n _ _ => 2 * n
  | .sp n => 2 * n + 1
  | .unitary _ n => n

def Smaller (H G : Index Q) : Prop := H.degree < G.degree

/-- Retain the even discriminant or unitary extension in the residual factor. -/
def SameFamily : Index Q → Index Q → Prop
  | .oddSO _, .oddSO _ | .sp _, .sp _ => True
  | .evenO _ η _, .evenO _ η' _ => η = η'
  | .unitary E _, .unitary E' _ => E = E'
  | _, _ => False

/-- Numerical data of a proper Levi. The block adjacent to the residual factor comes first.
At the split even endpoint a final hyperbolic plane with a torus is recorded using O₂. -/
structure ProperLevi (G : Index Q) where
  residual : Index Q
  same : G.SameFamily residual
  blocks : List ℕ
  nonempty : blocks ≠ []
  positive : ∀ k ∈ blocks, 0 < k
  balance : G.degree = residual.degree + 2 * blocks.sum
  boundary : residual = splitEven 0 → blocks.head? ≠ some 1

end Index

/-- Induction is by degree across all families. Every classical residual and each
individual general linear block of a proper Levi have strictly smaller degree. -/
def StandardDescentStatement (Q : Type u) : Prop :=
  WellFounded (Index.Smaller (Q := Q)) ∧
  ∀ (G : Index Q) (M : G.ProperLevi), M.residual.Smaller G ∧ ∀ k ∈ M.blocks, k < G.degree

/-- Nontrivial quadratic characters of the base Weil group. -/
abbrev Quadratic (W : Type u) [Group W] [TopologicalSpace W] :=
  {χ : W →* ℂˣ // Continuous χ ∧ (∃ w, χ w ≠ 1) ∧ ∀ w, χ w ^ 2 = 1}

variable {W : Type u} [Group W] [TopologicalSpace W]

/-- The two special linear factors are fixed under conjugation. -/
def quadraticAction (q : Quadratic W) : ConjugationData (ASource nonarchimedean q.val.ker) :=
  let w := q.property.2.1.choose
  let hw : w ^ 2 ∈ q.val.ker := by
    change q.val (w ^ 2) = 1
    rw [map_pow, q.property.2.2]
  ((ConjugationData.ofLift q.val.ker w hw).prodTrivial SL₂).prodTrivial SL₂

def discriminant (η : Option (Quadratic W)) : ASource nonarchimedean W →* ℂˣ :=
  match η with
  | none => 1
  | some q => q.val.comp ((weilProj nonarchimedean W).comp (MonoidHom.fst _ _))

namespace Index

/-- Use the quadratic Weil subgroup only for the unitary family. -/
abbrev Weil : Index (Quadratic W) → Type u
  | .unitary E _ => E.val.ker
  | _ => W

instance (G : Index (Quadratic W)) : Group G.Weil :=
  match G with
  | .oddSO _ | .sp _ | .evenO _ _ _ => inferInstanceAs (Group W)
  | .unitary E _ => inferInstanceAs (Group E.val.ker)

instance (G : Index (Quadratic W)) : TopologicalSpace G.Weil :=
  match G with
  | .oddSO _ | .sp _ | .evenO _ _ _ => inferInstanceAs (TopologicalSpace W)
  | .unitary E _ => inferInstanceAs (TopologicalSpace E.val.ker)

/-- Standard sign and determinant tests on a representative at the computed degree. -/
def Fits (G : Index (Quadratic W)) : AHom nonarchimedean G.Weil G.degree → Prop :=
  match G with
  | .oddSO n => ForOddSO n
  | .sp n => ForSp n
  | .evenO n η _ => ForEvenO n (discriminant η)
  | .unitary E n => ForUnitary (quadraticAction E) n

/-- GL conjugacy classes admitting a representative of the prescribed type. -/
abbrev Param (G : Index (Quadratic W)) :=
  {ψ : AClass nonarchimedean G.Weil G.degree // ∃ ρ, aClassOf ρ = ψ ∧ G.Fits ρ.val}

def Tempered (G : Index (Quadratic W)) (ψ : G.Param) : Prop := TemperedAClass ψ.val

def CoTempered (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  ∃ φ : G.Param, G.Tempered φ ∧ swapClass φ.val = ψ.val

end Index

section Examples
variable {Q : Type u}
open Index

example : (oddSO 2 : Index Q) ≠ splitEven 2 := by intro h; cases h
example : (oddSO 2 : Index Q).degree = (splitEven 2 : Index Q).degree := rfl
example : ¬ Smaller (oddSO 2 : Index Q) (splitEven 2) := Nat.lt_irrefl 4
example (q : Q) : (unitary q 3).degree = (sp 1 : Index Q).degree := rfl
example : (sp 0 : Index Q).degree = 1 := rfl
example (q : Q) : (unitary q 0).degree = 0 := rfl
example : (oddSO 0 : Index Q).degree = (splitEven 0 : Index Q).degree := rfl

/-- The split O₄ Borel has Levi GL₁ × O₂. -/
def splitFourLevi : (splitEven 2 : Index Q).ProperLevi where
  residual := splitEven 1
  same := rfl
  blocks := [1]
  nonempty := by decide
  positive := by simp
  balance := rfl
  boundary := by intro h; cases h

example (h : StandardDescentStatement Q) :
    Smaller (splitEven 1 : Index Q) (splitEven 2) := (h.2 _ splitFourLevi).1

example (q : Quadratic W) (ρ : AHom nonarchimedean W 4) :
    (evenO 2 (some q) (by simp)).Fits ρ ↔ ForEvenO 2 (discriminant (some q)) ρ := Iff.rfl
example (q : Quadratic W) (ρ : AHom nonarchimedean q.val.ker 3) :
    (unitary q 3).Fits ρ ↔ ForUnitary (quadraticAction q) 3 ρ := Iff.rfl
end Examples
end Langlands.Endoscopy.Classification
