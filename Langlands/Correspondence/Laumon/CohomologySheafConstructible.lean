import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import WeilConjectures.SixFunctors.ProEtale.Adic.AlgClosedField
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelConstructible

/-!
# Cohomology sheaves of bounded constructible complexes are constructible

Let `X` be a scheme whose underlying space is noetherian and `K` a bounded constructible complex
of `ℚ̄_ℓ`-modules on `X_proét`, an object of `Dᵇc(X)⟦ℚ̄_ℓ⟧`. This module proves that each
cohomology sheaf `𝓗ⁱK = curveCohomologySheaf ℓ X K i`, read as an `ℓ`-adic sheaf, is
constructible, and that its pullback to the spectrum of any field is lisse.

The proofs combine three results of weil-conjectures: constructible module objects over `ℚ̄_ℓ`
give constructible `ℓ`-adic sheaves on a noetherian space
(`AlgebraicGeometry.ProEtale.isAdicConstructibleSheaf_of_isConstructibleModuleObject`), pullback
preserves constructibility (`AlgebraicGeometry.ProEtale.IsAdicConstructibleSheaf.upperStar`),
and a constructible sheaf on the spectrum of a field is lisse
(`AlgebraicGeometry.ProEtale.IsAdicConstructibleSheaf.isAdicLisseSheaf_of_isField`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}

/-- **The cohomology sheaves of a bounded constructible complex are constructible.** On a scheme
with noetherian underlying space, the `i`-th cohomology sheaf of `K ∈ Dᵇc(X)⟦ℚ̄_ℓ⟧` is a
constructible `ℓ`-adic sheaf: its module object over `ℚ̄_ℓ` is the constructible cohomology
object `Hⁱ(K)`, up to the counit of `adicSheafEquivCondensedMod`. -/
theorem isAdicConstructibleSheaf_curveCohomologySheaf (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) :
    IsAdicConstructibleSheaf (curveCohomologySheaf ℓ X K i) :=
  isAdicConstructibleSheaf_of_isConstructibleModuleObject
    (IsConstructibleModuleObject.of_iso ((adicSheafEquivCondensedMod ℓ X).counitIso.app _).symm
      (K.property.2 i))

/-- **Cohomology sheaves are lisse over a field.** On a scheme `X` with noetherian underlying
space, the pullback of the `i`-th cohomology sheaf of `K ∈ Dᵇc(X)⟦ℚ̄_ℓ⟧` along any morphism
`Spec F → X` from the spectrum of a field is lisse: it is constructible, and constructible
sheaves on the spectrum of a field are lisse. -/
theorem isAdicLisseSheaf_upperStar_curveCohomologySheaf_of_isField
    [TopologicalSpace.NoetherianSpace X] {F : Type u} [Field F] (g : Spec (.of F) ⟶ X)
    (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) :
    IsAdicLisseSheaf ((g)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X K i)) :=
  ((isAdicConstructibleSheaf_curveCohomologySheaf ℓ X K i).upperStar g).isAdicLisseSheaf_of_isField

end Langlands.Henniart.Laumon
