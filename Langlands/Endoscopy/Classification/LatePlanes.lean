import Langlands.Endoscopy.Classification.LateLines

/-! # Tame self-dual planes at auxiliary places -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Matrix Weil

universe u

/-- The two-dimensional auxiliary summands in Arthur's construction, with
explicit determinant and separated pairs of inertia eigenvalues. -/
def LatePlanesStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {d : W →ₜ* Degree} {wild : Subgroup W}
    {n : ℕ} (C : TameCocycle d wild n) (m : ℕ), 2 * m < n →
    ∀ s : Fin m → ℂˣ, (∀ j, s j ^ 2 = 1) →
    ∃ r : Fin m → LRep nonarchimedean W 2,
      Function.Injective (fun j => lClassOf (r j)) ∧
      ∀ j, TameFactor wild (r j) ∧ HasParity (.untwisted _) (r j).val (s j : ℂ) ∧
        (∀ w, GeneralLinearGroup.det (lWeil (r j).val w) = (-s j) ^ (d w).toAdd) ∧
        let z := C.χ C.inertia ^ (j.val + 1)
        (lWeil (r j).val C.inertia).val = !![(z : ℂ), 0; 0, (↑(z⁻¹) : ℂ)]

end Langlands.Endoscopy.Classification
