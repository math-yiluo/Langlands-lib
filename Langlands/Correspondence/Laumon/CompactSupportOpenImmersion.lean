import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import Langlands.Correspondence.Laumon.WeilRealizationOperations
import WeilConjectures.WeilSheaf.LowerShriekOperations
import WeilConjectures.DeligneLaumon.Reduction.QuasiFiniteStalk
import WeilConjectures.WeilSheaf.FourierTraceAux

/-!
# Compactly supported cohomology of a compactly supported direct image
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section WeilComplex

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

variable {Y X : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k₀))] [X.Over (Spec (CommRingCat.of k₀))]
  [IsSeparated (X ↘ Spec (CommRingCat.of k₀))] [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))]
  [IsSeparated (Y ↘ Spec (CommRingCat.of k₀))] [LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (Y ↘ Spec (CommRingCat.of k₀))]
  (f : Y ⟶ X) [f.IsOver (Spec (CommRingCat.of k₀))] [IsSeparated f] [LocallyOfFiniteType f]
  [QuasiCompact f]

/-- **Compactly supported cohomology of a compactly supported direct image.** For a separated
quasi-compact morphism `f : Y ⟶ X` locally of finite type of separated `k₀`-schemes of finite
type and a Weil complex `K` on `Y`, `H_c^r(X ⊗ k̄, Rf₀! K) ≅ H_c^r(Y ⊗ k̄, K)` with their
Frobenius: by the composition isomorphism `R(a_X ∘ f)₀! ≅ R(a_X)₀! ∘ Rf₀!`, where `a_X ∘ f` is
the structure morphism of `Y`. -/
def compactlySupportedCohomologyDerivedLowerShriekEquiv (K : WeilComplex k₀ l Y) (r : ℤ) :
    (((WeilComplex.derivedLowerShriek k₀ l f).obj K).compactlySupportedCohomology r).Equiv
      (K.compactlySupportedCohomology r) :=
  let c := Classical.choice (WeilComplex.nonempty_iso_derivedLowerShriek_comp (k₀ := k₀) (l := l)
    f (X ↘ Spec (CommRingCat.of k₀)))
  let d := WeilComplex.derivedLowerShriekCongr (k₀ := k₀) (l := l)
    (f := Y ↘ Spec (CommRingCat.of k₀)) (f' := f ≫ (X ↘ Spec (CommRingCat.of k₀)))
    (CategoryTheory.comp_over (f := f) (S := Spec (CommRingCat.of k₀))).symm
  WeilComplex.cohomologyFrobeniusModuleEquivOfIso
    (eqToIso (Functor.comp_obj _ _ K).symm ≪≫ (c.app K).symm ≪≫ (d.app K).symm) r

end WeilComplex

section Realization

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- **Compact support is unchanged by extension by zero.** For a quasi-compact open immersion
`j : Y ⟶ X` of separated `k`-schemes of finite type and a bounded constructible complex `K` on
`Y`, `dim H^n_c(X_k̄, j_! K) = dim H^n_c(Y_k̄, K)` for every `n`. -/
theorem compactCohomologyDimension_openImmersionLowerShriek (j : Y ⟶ X) [IsOpenImmersion j.left]
    [QuasiCompact j.left] (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    compactCohomologyDimension k ℓ X
        ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ j).obj K)
        n =
      compactCohomologyDimension k ℓ Y K n := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  have : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
  have : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
  have : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
  let e := eqToIso (Functor.comp_obj _ _ K).symm ≪≫
    (weilRealizationOpenImmersionIso ℓ j).app K ≪≫ eqToIso (Functor.comp_obj _ _ K)
  let e' := (WeilComplex.cohomologyFrobeniusModuleEquivOfIso
    ((WeilComplex.derivedLowerShriek k ℓ (X.left ↘ Spec (.of k))).mapIso e) n).trans
      (compactlySupportedCohomologyDerivedLowerShriekEquiv j.left
        ((weilRealization k ℓ Y).obj K) n)
  exact LinearEquiv.finrank_eq e'.toLinearEquiv

/-- The compact-support Euler characteristic of an extension by zero along a quasi-compact open
immersion `j : Y ⟶ X` is that of the complex on `Y`: `χ_c(X_k̄, j_! K) = χ_c(Y_k̄, K)`. -/
theorem compactEulerCharacteristic_openImmersionLowerShriek (j : Y ⟶ X) [IsOpenImmersion j.left]
    [QuasiCompact j.left] (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    compactEulerCharacteristic k ℓ X
        ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ j).obj K) =
      compactEulerCharacteristic k ℓ Y K := by
  simp only [compactEulerCharacteristic, compactCohomologyDimension_openImmersionLowerShriek]

end Realization

end Langlands.Henniart.Laumon
