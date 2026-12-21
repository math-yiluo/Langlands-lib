import Langlands.Endoscopy.Tempered.MokComponents
import Langlands.Endoscopy.Tempered.WeakComponents

/-! # The determinant presentation of the unitary component ranges -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization MokComponents

universe j x

namespace WeakGlobalization.Signs
variable {ι : Type j} [Fintype ι] (B : Signs ι) {κ : Type}

/-- Enumerate the orthogonal multiplicity spaces. The sign of the scalar
minus identity on each is specified by the parity of its multiplicity. -/
def MokLabels (odd : κ → Bool) (tag : κ → ι) : Prop :=
  B.special = false ∧ Function.Injective tag ∧
  (∀ i, B.Active i ↔ ∃ k, tag k = i) ∧
  ∀ k, B.z (tag k) = if odd k then 1 else 0

variable {B}

/-- A bit equal to one records a determinant minus sign. -/
def mokSignsOf (tag : κ → ι) (a : B.raw) : κ → ℤˣ :=
  fun k => if a.val (tag k) = 0 then 1 else -1

/-- Compatibility of the component map with every choice of raw signs. -/
def ReadsMok (A : B.Presentation.{j,x}) (odd : κ → Bool) (tag : κ → ι)
    (α : A.S ≃ Components odd) : Prop :=
  (∀ p q, α (p + q) = α p * α q) ∧
  ∀ a, α (A.project a) = QuotientGroup.mk' _ (mokSignsOf tag a)

end WeakGlobalization.Signs

/-- Identify a sign presentation with the quotient by the central sign.
In the regular case the simultaneous reflections give exactly the elliptic set. -/
def MokSignsStatement : Prop :=
  ∀ {ι : Type j} [Fintype ι] {B : Signs ι} (A : B.Presentation.{j,x}),
    (∀ {κ : Type} (odd : κ → Bool) (tag : κ → ι), B.MokLabels odd tag →
      ∃ α : A.S ≃ Components odd, Signs.ReadsMok A odd tag α) ∧
    ∀ (q r : ℕ) (tag : Fin r → ι), B.MokLabels (odd1 q r) tag →
      (∀ i, B.mult i = 2 ↔ ∃ k, tag k = i ∧ k.val < q) →
      ∃ α : A.S ≃ Case1 q r, Signs.ReadsMok A (odd1 q r) tag α ∧
        ∀ p, Signs.InSum A .regular p ↔ α p ∈ ell1 q r

end Langlands.Endoscopy.Tempered
