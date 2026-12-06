import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! # Vanishing of homology of the third object of a distinguished triangle -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace Langlands.Henniart.Laumon

section Triangle

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _)

include hT

/-- For a distinguished triangle `T`, if `Hⁿ(T.obj₂)` and `Hⁿ⁺¹(T.obj₁)` vanish, so does
`Hⁿ(T.obj₃)`. -/
theorem isZero_homology_obj₃_of_isZero (n : ℤ)
    (h₂ : IsZero ((DerivedCategory.homologyFunctor C n).obj T.obj₂))
    (h₁ : IsZero ((DerivedCategory.homologyFunctor C (n + 1)).obj T.obj₁)) :
    IsZero ((DerivedCategory.homologyFunctor C n).obj T.obj₃) :=
  (DerivedCategory.HomologySequence.exact₃ T hT n (n + 1) rfl).isZero_X₂
    (h₂.eq_of_src _ _) (h₁.eq_of_tgt _ _)

/-- For a distinguished triangle `T`, if `Hⁿ(T.obj₂)` vanishes and `Hⁿ⁺¹(T.mor₁)` is a
monomorphism, then `Hⁿ(T.obj₃)` vanishes. -/
theorem isZero_homology_obj₃_of_mono (n : ℤ)
    (h₂ : IsZero ((DerivedCategory.homologyFunctor C n).obj T.obj₂))
    (hm : Mono ((DerivedCategory.homologyFunctor C (n + 1)).map T.mor₁)) :
    IsZero ((DerivedCategory.homologyFunctor C n).obj T.obj₃) :=
  (DerivedCategory.HomologySequence.exact₃ T hT n (n + 1) rfl).isZero_X₂
    (h₂.eq_of_src _ _) ((DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT n (n + 1) rfl).1 hm)

end Triangle

end Langlands.Henniart.Laumon
