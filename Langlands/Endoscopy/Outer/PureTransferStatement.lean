import Langlands.HarmonicAnalysis.Distribution.Basic

/-! # A pure tensor in the image of transfer from regular Shalika germs -/

noncomputable section
namespace Langlands.Endoscopy.Outer
open HarmonicAnalysis Filter
open scoped Topology

universe u v

/-- A distinguished regular nilpotent orbital integral and all the other
nilpotent orbital integrals, including the other regular ones. -/
structure Nilpotents (X : Type u) [TopologicalSpace X] where
  regular : Distribution X
  count : ℕ
  other : Fin count → Distribution X

variable {R : Type v} {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

def Nilpotents.Isolates (M : Nilpotents X) (f : SchwartzBruhat X) : Prop :=
  M.regular f = 1 ∧ ∀ j, M.other j f = 0

/-- The regular parameters in `R` are common to the three orbital families.
The bounds in `small` refer only to the eigenvalues on this particular side. -/
structure Germs (R : Type v) (X : Type u) [TopologicalSpace X] where
  nil : Nilpotents X
  orbital : R → Distribution X
  small : ℕ → Set R
  truncate : ℕ → SchwartzBruhat X → SchwartzBruhat X
  leading : R → ℂ
  remaining : Fin nil.count → R → ℂ

namespace Germs

/-- Local expansion, homogeneity in degree zero, separation on the nilpotent
cone and truncation on the adjoint quotient. -/
def Laws (A : Germs R X) (ray : R → ℕ → R) : Prop :=
  (∃ f, A.nil.regular f ≠ 0 ∧ ∀ j, A.nil.other j f = 0) ∧
  (∀ f, ∀ᶠ n in atTop, ∀ t ∈ A.small n,
    A.orbital t f = A.leading t * A.nil.regular f +
      ∑ j, A.remaining j t * A.nil.other j f) ∧
  (∀ t n, A.leading (ray t n) = A.leading t) ∧
  (∀ t k, ∀ᶠ n in atTop, ray t n ∈ A.small k) ∧
  (∀ k f, A.nil.regular (A.truncate k f) = A.nil.regular f ∧
    (∀ j, A.nil.other j (A.truncate k f) = A.nil.other j f) ∧
    ∀ t, A.orbital t (A.truncate k f) = (A.small k).indicator (fun r => A.orbital r f) t)

/-- The stable Shalika limit does not depend on the regular ray. -/
def StableLimit (A : Germs R X) (ray : R → ℕ → R) : Prop :=
  ∀ f, ∃ c : ℂ, ∀ t, Tendsto (fun n => A.orbital (ray t n) f) atTop (𝓝 c)

/-- Unrestricted transfer into the algebraic tensor product on the Lie algebra. -/
def Transfers (A : Germs R X) (B : Germs R Y) (C : Germs R Z) : Prop :=
  ∀ f, ∃ (n : ℕ) (g : Fin n → SchwartzBruhat Y) (h : Fin n → SchwartzBruhat Z),
    ∀ t, A.orbital t f = ∑ j, B.orbital t (g j) * C.orbital t (h j)

/-- A single matching tensor on the whole regular set. -/
def Matches (A : Germs R X) (B : Germs R Y) (C : Germs R Z)
    (f : SchwartzBruhat X) (g : SchwartzBruhat Y) (h : SchwartzBruhat Z) : Prop :=
  ∀ t, A.orbital t f = B.orbital t g * C.orbital t h

end Germs

/-- The target factors control the ray limits on the source. A common
spectral cutoff then gives one tensor with prescribed nilpotent integrals. -/
def PureTransferStatement : Prop :=
  ∀ {R : Type v} {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (A : Germs R X) (B : Germs R Y) (C : Germs R Z)
    (ray : R → ℕ → R) (split : R),
    A.Laws ray → B.Laws ray → C.Laws ray → B.StableLimit ray → C.StableLimit ray →
    A.Transfers B C → (∀ n, A.small n = B.small n ∩ C.small n) →
    A.leading split = 1 → B.leading split = 1 → C.leading split = 1 →
    ∃ f g h, A.nil.Isolates f ∧ B.nil.Isolates g ∧ C.nil.Isolates h ∧ A.Matches B C f g h

end Langlands.Endoscopy.Outer
