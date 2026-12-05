import Langlands.Correspondence.Laumon.LocalFourierUnramifiedTwistReduction
import Langlands.Correspondence.Laumon.LocalFourierStalkCanonicity
import Langlands.Correspondence.Laumon.LocalFourierInputTwist
import Langlands.Correspondence.Laumon.LocalFourierLisseLift

/-!
# Proof of the reduction of the unramified-twist compatibility

This file proves `LocalFourierUnramifiedTwistReductionStatement`: the statement
`LocalFourierUnramifiedTwistStatement` (Henniart 1988, §4.3) follows from
`LocalFourierBaseLineTensorStatement`. The latter compares, for one compatible system `T`, the
local Fourier stalk of the derived tensor product of an input with the pulled-back unramified
line to that of the input, twisting the arithmetic actions by the character. The input of the
lisse tensor product is identified with that derived tensor product
(`localFourierInputTensorIso`), the stalk map of this identification commutes with the
arithmetic actions (`localFourierStalkAction_comp_stalkMap`), and the arithmetic actions do not
depend on the compatible system (`localFourierStalkAction_eq_of_systems`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

/-- A map commuting with `a` and `b`, followed by a map intertwining `b` with `c` up to the
scalar `r`, intertwines `a` with `c` up to `r`. -/
theorem IsTwistedIntertwining.comp_of_comm {R : Type*} [Ring R] {M N P : ModuleCat R}
    {a : M ⟶ M} {b : N ⟶ N} {c : P ⟶ P} {f : M ⟶ N} {g : N ⟶ P} {r : R}
    (hf : a ≫ f = f ≫ b) (hg : IsTwistedIntertwining b c g r) :
    IsTwistedIntertwining a c (f ≫ g) r := by
  intro v
  have h : f.hom (a.hom v) = b.hom (f.hom v) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg (fun m : M ⟶ N => m.hom v) hf
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, h]
  exact hg _

section LocalFourier

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase) (S : LocalFourierSystem k)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "η" => puncturedEnd k FourierEnd.zero

/-- An isomorphism of inputs induces an isomorphism of local Fourier stalks. -/
@[simps]
def localFourierStalkMapIso {C C' : DΛ[η]} (g : C ≅ C') :
    localFourierStalk ℓ ψ φ C ≅ localFourierStalk ℓ ψ φ C' where
  hom := localFourierStalkMap ℓ ψ φ S g.hom
  inv := localFourierStalkMap ℓ ψ φ S g.inv
  hom_inv_id := by
    rw [← localFourierStalkMap_comp, g.hom_inv_id, localFourierStalkMap_id]
  inv_hom_id := by
    rw [← localFourierStalkMap_comp, g.inv_hom_id, localFourierStalkMap_id]

/-- An invertible map `e` of stalk complexes from the input `V ⊗ L|_η` to the input `V` that
twists the actions of a compatible system `T` by `χ` gives the twisted isomorphism for the input
`V ⊗ L` and the actions of any compatible system `S`. -/
theorem localFourierUnramifiedTwist_of_stalkComplexIso (T : LocalFourierSystem k)
    (χ : LocalNumerical.ladicUnramifiedCharacters (LaurentSeries k)
      (SeparableClosure (LaurentSeries k)) ℓ)
    (V : LocalFourierEndLisse k ℓ .zero)
    (e : pointStalkComplex Λ (localFourierChart k)
        (localFourierVanishingCycles ℓ ψ φ (localFourierInput ℓ V ⊗
          L((puncturedEndToBase k .zero)^*⟦Λ⟧).obj (unramifiedLineComplex ℓ χ)))
        (localFourierStrictPoint k) ⟶
      pointStalkComplex Λ (localFourierChart k)
        (localFourierVanishingCycles ℓ ψ φ (localFourierInput ℓ V)) (localFourierStrictPoint k))
    (he : IsIso e)
    (htw : ∀ σ' : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k),
      IsTwistedIntertwining
        (localFourierStalkAction ℓ ψ φ T (localFourierInput ℓ V ⊗
          L((puncturedEndToBase k .zero)^*⟦Λ⟧).obj (unramifiedLineComplex ℓ χ))
          (completionRestriction k σ'))
        (localFourierStalkAction ℓ ψ φ T (localFourierInput ℓ V) (completionRestriction k σ'))
        ((DerivedCategory.homologyFunctor _ 1).map e)
        (Profinite.PadicAlgCl.constRingHom ℓ (χ.1 σ' : PadicAlgCl ℓ))) :
    ∃ τ : localFourierStalk ℓ ψ φ (localFourierInput ℓ (fieldLisseTensor ℓ V
          ((unramifiedLine k ℓ χ).upperStar ℓ (puncturedEndToBase k .zero)))) ≅
        localFourierStalk ℓ ψ φ (localFourierInput ℓ V),
      ∀ σ' : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k),
        IsTwistedIntertwining
          (localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ (fieldLisseTensor ℓ V
            ((unramifiedLine k ℓ χ).upperStar ℓ (puncturedEndToBase k .zero))))
            (completionRestriction k σ'))
          (localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V) (completionRestriction k σ'))
          τ.hom (Profinite.PadicAlgCl.constRingHom ℓ (χ.1 σ' : PadicAlgCl ℓ)) := by
  let β := localFourierInputTensorIso ℓ V (unramifiedLine k ℓ χ)
  refine ⟨localFourierStalkMapIso ℓ ψ φ T β ≪≫
    (DerivedCategory.homologyFunctor _ 1).mapIso (@asIso _ _ _ _ e he), fun σ' => ?_⟩
  rw [localFourierStalkAction_eq_of_systems ℓ ψ φ S T,
    localFourierStalkAction_eq_of_systems ℓ ψ φ S T]
  exact IsTwistedIntertwining.comp_of_comm
    (localFourierStalkAction_comp_stalkMap ℓ ψ φ T β.hom _) (htw σ')

end LocalFourier

/-- **Local Fourier transforms commute with unramified twists**, from the base-change
compatibility of the local Fourier transforms with the unramified line. -/
theorem localFourierUnramifiedTwist_of_baseLineTensor
    (H : LocalFourierBaseLineTensorStatement.{u}) : LocalFourierUnramifiedTwistStatement.{u} := by
  intro k _ _ ℓ _ _ ψ φ S χ V L W
  obtain ⟨T, -, -, hT⟩ := H k ℓ ψ χ
  obtain ⟨κ, ⟨t⟩, hφ⟩ := hT φ
  obtain ⟨hiso, htw⟩ := hφ V t
  exact localFourierUnramifiedTwist_of_stalkComplexIso ℓ ψ φ S T χ V _ hiso (fun σ' => htw 1 σ')

/-- **Reduction of the unramified-twist compatibility**: `LocalFourierBaseLineTensorStatement`
implies `LocalFourierUnramifiedTwistStatement`. -/
theorem localFourierUnramifiedTwistReduction : LocalFourierUnramifiedTwistReductionStatement.{u} :=
  localFourierUnramifiedTwist_of_baseLineTensor

end Langlands.Henniart.Laumon
