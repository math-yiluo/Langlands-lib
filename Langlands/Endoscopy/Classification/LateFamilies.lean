import Langlands.Endoscopy.Classification.LateMarks
import Langlands.Endoscopy.Classification.LatePlanes

/-! # Simultaneous generic constituents for the auxiliary places -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField
namespace Langlands.Endoscopy.Classification
open Langlands.Global Parameter Parameter.LocalKind Weil

universe i u
namespace Late

/-- The ordinary index set has one extra line exactly in odd rank. -/
abbrev Slots (m : ℕ+) := Fin (m.val / 2) ⊕ Fin (m.val % 2)

def size {m : ℕ+} : Slots m → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)

variable {I : Type i} {W : Type u} [Group W] [TopologicalSpace W]

/-- Generic constituents before the Arthur factors are adjoined. -/
structure Family (wild : Subgroup W) (D : ConjugationData (LSource nonarchimedean W))
    (m : I → ℕ+) (s : I → ℂ) (A : I → Type) [∀ j, Fintype (A j)]
    (r : ∀ j, A j → ℕ) where
  total : ∀ j, ∑ a, r j a = (m j).val
  rep : ∀ j a, LRep nonarchimedean W (r j a)
  tame : ∀ j a, TameFactor wild (rep j a)
  parity : ∀ j a, HasParity D (rep j a).val (s j)

namespace Family
variable {wild : Subgroup W} {D : ConjugationData (LSource nonarchimedean W)}
    {m : I → ℕ+} {s : I → ℂ} {A : I → Type} [∀ j, Fintype (A j)] {r : ∀ j, A j → ℕ}
    (F : Family wild D m s A r)

def label (x : Σ j, A j) : Σ n, LClass nonarchimedean W n :=
  ⟨r x.1 x.2, lClassOf (F.rep x.1 x.2)⟩

def isolated (j : I) : Prop :=
  ∃ a : A j, ∀ x, F.label ⟨j, a⟩ = F.label x → (⟨j, a⟩ : Σ k, A k) = x

def det (j : I) (w : W) : ℂˣ :=
  ∏ a, Matrix.GeneralLinearGroup.det (lWeil (F.rep j a).val w)

end Family

/-- The properties needed of the local reciprocity projection for the ordinary marks. -/
structure Projection {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (d : W →ₜ* Degree) (wild : Subgroup W) where
  ab : W →ₜ* (FiniteCompletion K v)ˣ
  onto : Function.Surjective ab
  units : ∀ w, d w = 1 → ab w ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units
  principal : ∀ w ∈ wild,
    ValuativeRel.valuation (FiniteCompletion K v) ((ab w).val - 1) < 1

end Late

open Late in
/-- The same rank bound suffices for the two kinds of auxiliary family. -/
def LateFamiliesStatement : Prop :=
  ∀ {I : Type i} [Fintype I] (m : I → ℕ+) {W : Type u} [Group W] [TopologicalSpace W]
    {d : W →ₜ* Degree} {wild : Subgroup W} {n : ℕ} (_C : TameCocycle d wild n),
    (∑ j, (m j).val) < n →
    (∀ {K : Type} [Field K] [NumberField K] {v : FinitePlace K} (M : Marks v)
      (p : Projection v d wild) (orth : I → Prop) (first other : I),
      (∀ j, ¬orth j → Even (m j).val) →
      ∃ F : Family wild (.untwisted _) m (fun j => if orth j then 1 else -1)
          (fun j => Slots (m j)) (fun j => size (m := m j)),
        (∀ j, Function.Injective (fun a => F.label ⟨j, a⟩)) ∧
        F.isolated first ∧ F.isolated other ∧
        ∀ j w, F.det j w = M.det m orth first other j (p.ab w)) ∧
    ∀ η : Quadratic W, (∀ w, w ∈ η.val.ker ↔ Even (d w).toAdd) →
      ∀ s : I → ℂˣ, (∀ j, s j ^ 2 = 1) →
      ∃ F : Family (wild.comap η.val.ker.subtype) (quadraticLAction η) m (fun j => s j)
          (fun j => Fin (m j).val) (fun _ _ => 1), Function.Injective F.label

end Langlands.Endoscopy.Classification
