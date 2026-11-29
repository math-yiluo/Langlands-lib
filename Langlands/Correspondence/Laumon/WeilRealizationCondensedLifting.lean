import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierRealization

/-! # Lifting along condensed geometric-fibre descent -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
  [Fact (ringChar k ≠ ℓ)] (X : Over (Spec (.of k)))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "R" => weilRealization k ℓ X
local notation "A" => ObjectProperty.ι (boundedConstructible (condensedRingObj Λ X.left))

private abbrev condensedDerivedDescent := (geometricFiberWeilLowerStar Λ X.hom).mapDerivedCategory

local notation "J" => condensedDerivedDescent ℓ X

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private def weilRealizationCompCondensedIso :
    letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
    R ⋙ ((WeilComplex.objectProperty k ℓ X.left).ι ⋙
      (ProEtaleWeilSheaf.derivedEquivCondensed k ℓ X.left).functor) ≅ A ⋙ J := by
  letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  exact WeilComplex.finiteBaseNativeDescentComparison

/-- Fully faithful condensed geometric-fibre descent on the arithmetic constructible
subcategory implies fully faithful native Weil realization. -/
def weilRealizationFullyFaithfulOfCondensed (h : (A ⋙ J).FullyFaithful) : (R).FullyFaithful := by
  letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  let C := (WeilComplex.objectProperty k ℓ X.left).ι ⋙
    (ProEtaleWeilSheaf.derivedEquivCondensed k ℓ X.left).functor
  have hC : C.Faithful := inferInstanceAs
    ((WeilComplex.objectProperty k ℓ X.left).ι ⋙
      (ProEtaleWeilSheaf.derivedEquivCondensed k ℓ X.left).functor).Faithful
  let hRC : (R ⋙ C).FullyFaithful := h.ofIso (weilRealizationCompCondensedIso ℓ X).symm
  exact @Functor.FullyFaithful.ofCompFaithful _ _ _ _ _ _ (R) C hC hRC

end Langlands.Henniart.Laumon

