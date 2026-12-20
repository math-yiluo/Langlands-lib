import Langlands.Endoscopy.Tempered.ComponentSum
import Langlands.Endoscopy.Tempered.RestrictedComparisonStatement

/-! # Identifying the indices of a restricted comparison with global components

A restricted comparison `D : RestrictedComparison X F` is indexed by an abstract
finite set `X` and evaluated on abstract tests `D.Z`. In Arthur, *The endoscopic
classification of representations*, (6.4.2), and in Mok, *Endoscopic classification
of representations of quasi-split unitary groups*, (7.4.5), (7.4.6), the two terms
are the global linear forms `ḟ_Ġ(φ̇, ẋ)` and `ḟ'_Ġ(φ̇, ẋ)` of a global pair, where
`x ↦ ẋ` identifies the local components with a set of global components and `ḟ`
is a global test function. A `ComponentTerms.Localization` records exactly this
identification, and `ComponentTerms.SummedOn` states the resulting conclusion for a
set of components. -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

universe uS uH uX uF uT uI uP uK uA uZ

namespace ComponentTerms

/-- An identification of a restricted comparison `D` with the terms of a global pair
`C` on a set `T` of its components: a bijection `comp : X ≃ T` (the map `x ↦ ẋ`), a
global test function `test w` for each test `w ∈ D.Z`, and the equalities of the
two terms of `D` with the operator and endoscopic linear forms of `C` at the
corresponding component and global test function. -/
structure Localization (C : ComponentTerms.{uS,uH}) (T : Finset C.S) {X : Type uX}
    {F : Type uF} (D : RestrictedComparison.{uX,uF,uT,uI,uP,uK,uA,uZ} X F) where
  /-- The map `x ↦ ẋ` onto the set `T` of global components. -/
  comp : X ≃ T
  /-- The global test function attached to a test of `D`. -/
  test : D.Z → C.H
  /-- The operator term of `D` is `ḟ_Ġ(φ̇, ẋ)`. -/
  operatorTerm_eq : ∀ i w, D.operatorTerm i w = C.op (comp i) (test w)
  /-- The endoscopic term of `D` is `ḟ'_Ġ(φ̇, ẋ)`. -/
  endoscopicTerm_eq : ∀ i w, D.endoscopicTerm i w = C.endo (comp i) (test w)

/-- If the generic signed sum over `T` vanishes on every global test function, then
every restricted comparison localized at `T` satisfies `Summed`. -/
theorem Localization.summed {C : ComponentTerms.{uS,uH}} {T : Finset C.S} {X : Type uX}
    [Fintype X] {F : Type uF} {D : RestrictedComparison.{uX,uF,uT,uI,uP,uK,uA,uZ} X F}
    (L : C.Localization T D) (hC : C.Generic) (hT : ∀ g, C.signedSum T g = 0) :
    D.Summed := by
  intro w
  rw [sum_sub_eq_signedSum hC T L.comp (L.test w) (fun i => D.operatorTerm i w)
    (fun i => D.endoscopicTerm i w) (fun i => L.operatorTerm_eq i w)
    (fun i => L.endoscopicTerm_eq i w)]
  exact hT _

/-- The conclusion for one global pair with component-indexed terms `C`, on a set `T`
of its components: the signed sum over `T` vanishes on every global test function;
for generic parameters (`s_ψ = 1`, `ε^G_ψ = 1`) this is the identity
`∑_{x ∈ T} (f'_G(ψ, x) − f_G(ψ, x)) = 0`, endoscopic term first, as in Arthur (6.4.2);
and every restricted comparison localized at `T` satisfies `Summed`. -/
def SummedOn (C : ComponentTerms.{uS,uH}) (T : Finset C.S) : Prop :=
  (∀ f, C.signedSum T f = 0) ∧
  (C.Generic → ∀ f, ∑ y ∈ T, (C.endo y f - C.op y f) = 0) ∧
  ∀ {X : Type uX} [Fintype X] {F : Type uF}
    (D : RestrictedComparison.{uX,uF,uT,uI,uP,uK,uA,uZ} X F),
    C.Generic → C.Localization T D → D.Summed

/-- The vanishing of the signed sum over `T` gives `SummedOn`: the generic form by
`signedSum_of_generic`, and `Summed` by `Localization.summed`. -/
theorem summedOn_of_vanishing {C : ComponentTerms.{uS,uH}} {T : Finset C.S}
    (h : ∀ f, C.signedSum T f = 0) :
    SummedOn.{uS,uH,uX,uF,uT,uI,uP,uK,uA,uZ} C T := by
  refine ⟨h, fun hC f => ?_, fun D hC L => L.summed hC h⟩
  rw [← signedSum_of_generic hC]
  exact h f

end ComponentTerms

end Langlands.Endoscopy.Tempered
