import Langlands.Endoscopy.Tempered.GenericCoefficientStatement

/-! # An intrinsic generic subrepresentation -/
namespace Langlands.Endoscopy.Tempered
open Whittaker

universe g x v i y z

/-- In a representation with a finite irreducible splitting, a generic
irreducible subrepresentation gives a nonzero Whittaker functional on the
whole space. If the Whittaker space has dimension one, every intertwiner
from a generic irreducible representation lands in this subrepresentation. -/
def GenericCopyStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G]
    {X : Type x} [AddCommGroup X] [Module ℂ X] (R : Representation ℂ G X)
    (_D : Splitting.{g,x,v,i} R) (U : Subgroup G) (χ : U →* ℂˣ)
    {Y : Type y} [AddCommGroup Y] [Module ℂ Y] (π : Representation ℂ G Y)
    (j : π.IntertwiningMap R), π.IsIrreducible → Nontrivial (functionals U χ π) → j ≠ 0 →
      Nontrivial (functionals U χ R) ∧
      (Module.finrank ℂ (functionals U χ R) = 1 →
        ∀ {Z : Type z} [AddCommGroup Z] [Module ℂ Z] (σ : Representation ℂ G Z)
          (k : σ.IntertwiningMap R), σ.IsIrreducible → Nontrivial (functionals U χ σ) →
          Set.range k ⊆ Set.range j)

end Langlands.Endoscopy.Tempered
