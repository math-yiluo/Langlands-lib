import Langlands.Correspondence.Laumon.ConstantExtensionTrait
import Langlands.Correspondence.Laumon.StrictTraitBaseChangeGalois
import Langlands.Correspondence.Laumon.StrictTraitBaseChangeSpecialization

/-!
# Constant base change of the strict target trait

The theorem `strictTraitConstantBaseChange` proves `StrictTraitConstantBaseChangeStatement`. It
combines three results: the trait clauses of the constant extension (`constantExtensionTrait`),
and the specialization and Galois comparisons for two charts over compatible maps to the strict
end ring (`strictChartBaseChangeSpecialization_proof` and
`strictChartBaseChangeGaloisCompatibility_proof`), instantiated at the inclusions
`R → R₁ → R^nr`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

/-- **Constant base change of the strict target trait.** For a finite field `k` and a finite
subfield `k₁` of the geometric constants containing `k`, the trait `R₁ = R^nr ∩ K₁` satisfies the
trait clauses of `ConstantExtensionTraitStatement`, and for every chart, coefficient sheaf and
complex the inclusions `R → R₁ → R^nr` satisfy the specialization comparison and, for every `σ`
fixing `K₁`, the Galois compatibility. -/
theorem strictTraitConstantBaseChange : StrictTraitConstantBaseChangeStatement.{u} :=
  fun _ _ _ k₁ _ hk₁ hk => ⟨constantExtensionTrait k₁ hk₁ hk, fun _ f Λ _ _ B =>
    ⟨strictChartBaseChangeSpecialization_proof (constantExtensionMap k₁) f (endStrictRingHom _)
        (constantExtensionRing k₁).subtype (constantExtensionMap_comp k₁) Λ B,
      fun σ hσ => strictChartBaseChangeGaloisCompatibility_proof (constantExtensionMap k₁) f
        (endStrictRingHom _) (constantExtensionRing k₁).subtype (constantExtensionMap_comp k₁) Λ B σ
        (strictRingGalois_comp_endStrictRingHom σ) (constantExtensionGalois_comp k₁ σ hσ)⟩⟩

end Langlands.Henniart.Laumon
