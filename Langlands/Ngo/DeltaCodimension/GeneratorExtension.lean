import Langlands.Ngo.ToralGenerators
import Langlands.Ngo.ToralScalarExtension

/-! # Compatibility of basic toral invariants with field extensions -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {K Ω : Type*} [Field K] [Field Ω]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : RootDatum ι X Y}

/-- Agreement of basic invariants under the given field map, in every integral basis. -/
def CompatibleGenerators (φ : K →+* Ω) (F : ToralGenerators K P) (G : ToralGenerators Ω P) : Prop :=
  ∀ B i, G.polynomial B i = MvPolynomial.map φ (F.polynomial B i)

/-- Basic invariants extend with their degrees. In compatible coordinates
extension of scalars on the quotient acts coefficientwise. -/
def GeneratorExtensionStatement : Prop :=
  ∀ (K Ω : Type*) [Field K] [Field Ω] (φ : K →+* Ω)
    (ι X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] (P : RootDatum ι X Y) [Finite P.weylGroup]
    (F : ToralGenerators K P),
    letI := φ.toAlgebra
    (∃ G : ToralGenerators Ω P, CompatibleGenerators φ F G ∧ G.degree = F.degree) ∧
    ∀ G : ToralGenerators Ω P, CompatibleGenerators φ F G →
      ∀ p, G.equiv (MvPolynomial.map φ p) = invariantScalarMap K Ω P (F.equiv p)

end Langlands.Ngo.DeltaCodimension
