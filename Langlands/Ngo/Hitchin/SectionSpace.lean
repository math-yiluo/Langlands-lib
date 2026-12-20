import Langlands.Ngo.Hitchin.SectionCoordinates

/-! # Affine space of sections of a linear coefficient scheme -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open Langlands.Scheme.Modules Langlands.AlgebraicGeometry.Modules
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

universe u

namespace Langlands.Ngo.Hitchin

/-- A finite dimensional affine space representing the functor of sections on
all test schemes, with finite type asserted for the structure morphism. -/
def HasAffineSectionSpace {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    (C : Over X.left) : Prop :=
  ∃ (J : Type u) (_ : Finite J),
    let S := Spec (CommRingCat.of k)
    let A := Over.mk (𝔸(J; S) ↘ S)
    LocallyOfFiniteType A.hom ∧ QuasiCompact A.hom ∧ Nonempty ((schemeYoneda S).obj A ≅ base X C)

/-- The section functor of a linear coefficient scheme with coherent
coefficients on a proper scheme over a field is a finite dimensional affine space. -/
def SectionSpaceStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
    (C : Over X.left) {ι : Type u} [Finite ι] (E : ι → X.left.Modules),
    (∀ i, (E i).IsQuasicoherent) → (∀ i, HasFiniteAffineSections (E i)) →
    LinearStructure C E → HasAffineSectionSpace X C

/-- Application to the weighted coefficient presentations used for the
regular and pointed bases. -/
theorem SectionSpaceStatement.of_split (h : SectionSpaceStatement.{u})
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
    {D : LineBundle X.left} {C : Over X.left} (p : HasSplitPresentation D C) :
    HasAffineSectionSpace X C := by
  obtain ⟨ι, hι, E, r, w, hr, _, _, ⟨L⟩⟩ := p
  have H := fun i => SectionCoordinates.coherent_twist (E i) (hr i) D (w i)
  exact h k X C _ (fun i => (H i).1) (fun i => (H i).2) L

end Langlands.Ngo.Hitchin
