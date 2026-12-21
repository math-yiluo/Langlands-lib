import Langlands.Stabilization.Elliptic.RationalImage
import Langlands.GroupScheme.GeometricConjugacyInjection
import Mathlib.RingTheory.Flat.Basic

/-! # The image of rational conjugacy classes under localization -/

open AlgebraicGeometry Langlands.Global Langlands.GroupScheme NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Elliptic

/-- In each geometric class, localization reaches precisely the adelic
conjugacy classes containing a rational point. -/
theorem rationalImage (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] : RationalImageStatement F G := by
  have : Nontrivial (GeometricAdeles F) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right
      F (Adeles F) (AlgebraicClosure F) (AdeleRing.algebraMap_injective (𝓞 F) F)
  have hinj : Function.Injective (fromClosure F G) :=
    conjClassesMap_injective_of_isAlgClosed F G (AlgebraicClosure F)
      (CommAlgCat.of F (GeometricAdeles F)) (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)
  refine ⟨hinj, fun z a => ?_⟩
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨x, hx⟩ := c.val.exists_rep
    exact ⟨x, congrArg (ConjClasses.map (extendSection F G (Adeles F))) hx⟩
  · rintro ⟨x, hx⟩
    let z' := ConjClasses.mk (extendSection F G (AlgebraicClosure F) x)
    have hz : z' = z := by
      apply hinj
      have h := (localize F G z' (rationalClass F G z' x rfl)).property
      exact h.symm.trans ((congrArg (fromAdeles F G) hx).trans a.property)
    exact ⟨rationalClass F G z x hz, Subtype.ext hx⟩

end Langlands.Stabilization.Elliptic
