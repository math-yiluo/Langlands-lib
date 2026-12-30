import Langlands.Stabilization.Descent.CoveringUnipotent
import Langlands.Stabilization.Geometric.SplittingFactors

/-! # Passage from local to global weighted covering identities -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global Langlands.Stabilization.Geometric GMFamily Endoscopy.Weighted.OrbitalGerm
open scoped Classical

namespace CoveringSplitting

/-- Representatives over a block of places, with the character on them. -/
structure Block where
  U : Type
  [fin : Fintype U]
  χ : U → ℂˣ

attribute [instance] Block.fin

def Block.mean (B : Block) (f : B.U → ℂ) : ℂ :=
  (Nat.card B.U : ℂ)⁻¹ * ∑ u, (B.χ u : ℂ) * f u

/-- Paired expansions of weighted integrals. The singleton rule is the
local covering input. The two binary sums have the same Arthur factors
in common relative coordinates. -/
inductive Splits {ι : Type} : Finset ι → (B : Block) → ℂ → (B.U → ℂ) → Prop
  | local_eq (v : ι) (B : Block) (f : B.U → ℂ) :
      Splits {v} B (B.mean f) f
  | zero (S : Finset ι) (B : Block) : Splits S B 0 0
  | add {S : Finset ι} {B : Block} {x y : ℂ} {f g : B.U → ℂ} :
      Splits S B x f → Splits S B y g → Splits S B (x + y) (f + g)
  | scale {S : Finset ι} {B : Block} {x : ℂ} {f : B.U → ℂ} (c : ℂ) :
      Splits S B x f → Splits S B (c * x) (c • f)
  | binary {S T : Finset ι} (hs : S.Nonempty) (ht : T.Nonempty) (hd : Disjoint S T)
      (B L K : Block) (e : B.U ≃ L.U × K.U)
      (he : ∀ u, B.χ u = L.χ (e u).1 * K.χ (e u).2)
      {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : Finset E) (a : Submodule ℝ E) (hr : IsRootSet R) (ha : IsLeviSpace R a)
      (x y : Submodule ℝ E → Submodule ℝ E → ℂ)
      (f : Submodule ℝ E → Submodule ℝ E → L.U → ℂ)
      (g : Submodule ℝ E → Submodule ℝ E → K.U → ℂ)
      (left : ∀ M ∈ leviSpaces R a, ∀ N ∈ leviSpaces R a, Splits S L (x M N) (f M N))
      (right : ∀ M ∈ leviSpaces R a, ∀ N ∈ leviSpaces R a, Splits T K (y M N) (g M N)) :
      Splits (S ∪ T) B (geometricSplit R a (fun M N => x M N * y M N))
        (fun u => geometricSplit R a (fun M N => f M N (e u).1 * g M N (e u).2))

/-- The two sides of each proper weighted comparison are split on
generators upstairs, for each neighboring test downstairs. -/
def OnGenerators {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {A U : Type} [Group A] [Fintype U] {χ : U → ℂˣ}
    (X : CoveringUnipotent.Expansion F V A U χ) : Prop :=
  ∀ i (j : X.proper i),
    let k := X.child i j
    CoveringLeviRatio.Measures F (X.D i).t (X.D k).t (X.D i).ts (X.D k).ts ∧
    ∃ s : Set (Dist (X.D k).up), Submodule.span ℂ s = (X.C k).above ∧
      ∀ d ∈ s, ∀ f : (X.C i).near, Splits V ⟨U, χ⟩
        (X.weighted i j f (((X.D k).pull 1).dualMap d))
        (fun u => X.weightedStar i j f u d)

end CoveringSplitting

open CoveringSplitting

/-- MW VII.4.4 (6) by the splitting argument. -/
def CoveringSplittingStatement : Prop :=
  (∀ {ι : Type} {S : Finset ι} {B : Block} {x : ℂ} {f : B.U → ℂ},
    Splits S B x f → x = B.mean f) ∧
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {A U : Type} [Group A] [Fintype U] {χ : U → ℂˣ}
    (X : CoveringUnipotent.Expansion F V A U χ),
    OnGenerators X → X.Compatible

end Langlands.Stabilization.Descent
