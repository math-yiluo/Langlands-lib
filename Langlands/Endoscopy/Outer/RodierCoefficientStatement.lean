import Langlands.Endoscopy.Outer.LocalTestStatement
import Langlands.Endoscopy.Outer.WhittakerTraceStatement

/-! # Twisted regular coefficient from compact approximation -/

noncomputable section
namespace Langlands.Endoscopy.Outer
open Langlands.Endoscopy.Classification Whittaker HarmonicAnalysis Filter MeasureTheory
open scoped _root_.Topology

universe g r

/-- A compact approximation with a specified normalized idempotent.
The two test sequences on the group and the Lie algebra are compared
only after descent. -/
structure RodierSequence (L : LocalGroup.{g}) (ε : L.X) (X : Type g) [TopologicalSpace X] where
  K : ℕ → OpenSubgroup L.X
  compact : ∀ n, IsCompact (K n : Set L.X)
  connected : ∀ n, K n ≤ L.identity
  η : ∀ n, K n →* ℂˣ
  stable : ∀ n, Preserves ε (K n).toSubgroup (η n)
  t : ℕ → L.X
  commutes : ∀ n, Commute ε (t n)
  projector : ℕ → SchwartzBruhat L.X
  inside : ∀ n (k : K n), projector n k.val =
    ((L.haar (K n : Set L.X)).toReal : ℂ)⁻¹ * ((η n k : ℂ)⁻¹)
  outside : ∀ n x, x ∉ K n → projector n x = 0
  lie : ℕ → SchwartzBruhat X

variable {L : LocalGroup.{g}} {ε : L.X} {X : Type g} [TopologicalSpace X]
  {Q : Type g} {V : Type r} [AddCommGroup V] [Module ℂ V]

namespace RodierSequence

variable (R : RodierSequence L ε X)

def twisted (n : ℕ) : SchwartzBruhat L.X :=
  Hecke.TestFunction.leftTranslate ε (R.projector n)

def space (π : Representation ℂ L.X V) (n : ℕ) : Submodule ℂ V where
  carrier := {v | ∀ k : R.K n, π k.val v = (R.η n k : ℂ) • v}
  zero_mem' := by intro k; simp
  add_mem' := by
    intro x y hx hy k
    rw [map_add, hx k, hy k, smul_add]
  smul_mem' := by
    intro a x hx k
    rw [map_smul, hx k, smul_comm]

/-- The dual of the compact approximation map in regular degree. -/
def restriction (U : Subgroup L.X) (χ : U →* ℂˣ) (π : Representation ℂ L.X V) (n : ℕ) :
    functionals U χ π →ₗ[ℂ] Module.Dual ℂ (R.space π n) where
  toFun ℓ := ℓ.val.comp ((π (R.t n)).comp (R.space π n).subtype)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Stabilizes (U : Subgroup L.X) (χ : U →* ℂˣ) (π : Representation ℂ L.X V) : Prop :=
  ∀ᶠ n in atTop, Function.Bijective (R.restriction U χ π n)

/-- The two sequences enter the domain of the local expansion.
The descent identity is required for invariant distributions independently
of any particular representation. -/
def Compatible [Zero X] (D : Chart X (SchwartzBruhat L.X) Q) (M : Nilpotents X) : Prop :=
  (∀ f, ∀ S ∈ 𝓝 (0 : X), ∀ᶠ n in atTop, Function.support (D.shrink n f) ⊆ S) ∧
  (∀ S ∈ 𝓝 (0 : X), ∀ᶠ n in atTop, Function.support (R.lie n) ⊆ S) ∧
  (∀ᶠ n in atTop, M.Isolates (D.fourier (R.lie n))) ∧
  ∀ᶠ n in atTop, ∀ T : Distribution L.X, T.IsConjugationInvariant →
    T (R.twisted n) = T (D.lift (R.lie n))

end RodierSequence

/-- Local expansion with unrestricted regular and remaining coefficients. -/
def Chart.LocalExpansion [Zero X] (D : Chart X (SchwartzBruhat L.X) Q)
    (M : Nilpotents X) (π : LocalGroup.Irr.{g,r} L) (c : ℂ) : Prop :=
  ∃ (a : Fin M.count → ℂ) (S : Set X), S ∈ 𝓝 (0 : X) ∧
    ∀ f : SchwartzBruhat X, Function.support f ⊆ S →
      D.jacobian * L.theta π (D.lift f) =
        c * M.regular (D.fourier f) + ∑ j, a j * M.other j (D.fourier f)

/-- Determine the twisted coefficient, also for zero Whittaker space. -/
def RodierCoefficientStatement : Prop :=
  ∀ {L : LocalGroup.{g}} [Measure.IsMulRightInvariant L.haar]
    {ε : L.X} {U : Subgroup L.X} {χ : U →* ℂˣ} (h : Preserves ε U χ)
    {X : Type g} [TopologicalSpace X] [Zero X] {Q : Type g}
    (D : Chart X (SchwartzBruhat L.X) Q) (M : Nilpotents X) (R : RodierSequence L ε X)
    (π : LocalGroup.Irr.{g,r} L) (c : ℂ),
    ε ^ 2 = 1 → R.Compatible D M → R.Stabilizes U χ (L.model π).representation →
    D.LocalExpansion M π c →
    (∀ᶠ n in atTop, L.theta π (R.twisted n) = whittakerTrace h (L.model π).representation) ∧
    c = D.jacobian * whittakerTrace h (L.model π).representation ∧
    D.Expands M (evaluates (L := L) (fun _ : Unit => π))
      (fun _ => D.jacobian * whittakerTrace h (L.model π).representation)

end Langlands.Endoscopy.Outer
