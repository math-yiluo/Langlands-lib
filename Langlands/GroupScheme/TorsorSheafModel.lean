import Langlands.GroupScheme.TorsorQuotientComparison

/-! # Representing fppf sheaf torsors and comparing quotient groupoids -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme

/-- A sheaf torsor under an affine flat group scheme locally of finite
presentation is represented by an affine fppf scheme over the base. -/
def PresheafTorsor.Fppf.RepresentabilityStatement : Prop :=
  ∀ {S : Scheme.{u}} (G : GroupScheme S) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (P : PresheafTorsor.Fppf G),
    ∃ X : Over S, IsAffineHom X.hom ∧ Flat X.hom ∧ LocallyOfFinitePresentation X.hom ∧
      Surjective X.hom ∧ Nonempty (P.F.RepresentableBy X)

variable {S : Scheme.{u}} (G : GroupScheme S) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom] (Z : Over S) [ModObj G.X Z]
  (h : PresheafTorsor.Fppf.RepresentabilityStatement.{u})

namespace FppfTorsor.QuotientObject

include h in
lemma toSheaf_isEquivalence : (toSheaf G Z).IsEquivalence where
  faithful := inferInstance
  full := inferInstance
  essSurj := by
    constructor
    intro A
    obtain ⟨X, _, hflat, hlfp, hsurj, e⟩ := h G A.P
    exact (essImage_toSheaf_iff G Z A).mpr ⟨X, hflat, hlfp, hsurj, e⟩

/-- The equivalence sends a scheme torsor with its equivariant map to its
sheaf of points with the induced equivariant natural transformation. -/
def sheafEquivalence : QuotientObject G Z ≌ PresheafTorsor.QuotientObject G Z := by
  letI := toSheaf_isEquivalence G Z h
  exact (toSheaf G Z).asEquivalence

end FppfTorsor.QuotientObject

end Langlands.GroupScheme
