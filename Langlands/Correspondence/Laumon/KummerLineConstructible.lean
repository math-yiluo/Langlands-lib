import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TameFourier
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.HomologyZero
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IndConstructibleHeart
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleLowerStarOfIsProper
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleTensorObj

/-!
# The Kummer lines are constructible

Let `k` be a field, `ℓ` a prime different from the characteristic of `k`, `Λ = Q̄_ℓ` the
coefficients, `n > 0`, `ζ₀ ∈ k` a primitive `n`-th root of unity and `χ : ℤ/n → Q̄_ℓ` a character
of `μ_n(k) = ⟨ζ₀⟩ ≅ ℤ/n`. The Kummer line `kummerLine k ℓ n hζ₀ χ` on `𝔾_m` is a constructible
module object, so its complex in degree `0` is bounded constructible
(`boundedConstructible_kummerLine`). This is one of the clauses of
`KummerGaussFourierStatement`, and it holds for every character `χ`, trivial or not.

The Kummer covering `π : t ↦ tⁿ` is finite (`isFinite_kummerCoverπ`), hence proper and of finite
type. The unit `Λ` on the covering is constructible, and `ℓ` is invertible in `k`, so the proper
pushforward `Rπ_* (Λ[0])` is bounded constructible. Its degree `0` cohomology is the underived
pushforward `π_* Λ`, that is `kummerPushforward`, which is therefore constructible
(`isConstructibleModuleObject_kummerPushforward`). The Kummer line is the image of the
endomorphism `kummerProjector` of `kummerPushforward`. That image is the kernel of the cokernel
map, and on the Noetherian scheme `𝔾_m` kernels and cokernels of maps between constructible
module objects are constructible (`isConstructibleModuleObject_kummerLine`).
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

/-- The Kummer covering `t ↦ tⁿ` of `𝔾_m` is a finite morphism: it is the base change along
`𝔾_m ⟶ Spec Γ(𝔾_m)` of the finite morphism given by the monic extension
`Γ(𝔾_m) ⟶ Γ(𝔾_m)[T]/(Tⁿ - x)`. -/
instance isFinite_kummerCoverπ :
    IsFinite ((fourierPuncturedLine k).left.kummerCoverπ n (puncturedCoordinate k)) := by
  have := Scheme.isFinite_kummerStructureMap (Y := (fourierPuncturedLine k).left) (n := n)
    (f := puncturedCoordinate k)
  change IsFinite (pullback.fst _ _)
  infer_instance

/-- The pushforward of the coefficients along the Kummer covering is constructible. It is the
degree `0` cohomology of the derived pushforward along the proper morphism `t ↦ tⁿ`, which is
bounded constructible. -/
theorem isConstructibleModuleObject_kummerPushforward :
    IsConstructibleModuleObject
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (fourierPuncturedLine k).left)
      (kummerPushforward k ℓ n) := by
  have h := boundedConstructible_rightDerivedLowerStar_of_isProper_padicAlgClRingObj_of_finiteType
    ℓ ((fourierPuncturedLine k).left.kummerCoverπ n (puncturedCoordinate k))
    (fourierPuncturedLine k).hom _
    (boundedConstructible_singleFunctor_zero_obj (Profinite.padicAlgClRingObj ℓ) _
      (isLocallyFree_tensorUnit (Profinite.padicAlgClRingObj ℓ)
        (kummerCovering k n)).isConstructibleModuleObject)
  exact (h.2 0).of_iso ((Functor.singleFunctorCompRightDerivedFunctorCompHomologyFunctorZeroIso
    (CondensedRing.lowerStar (Profinite.padicAlgClRingObj ℓ)
      ((fourierPuncturedLine k).left.kummerCoverπ n (puncturedCoordinate k)))).app _)

/-- `𝔾_m` over a field is a Noetherian topological space, being of finite type over `Spec k`. -/
instance noetherianSpace_fourierPuncturedLine :
    TopologicalSpace.NoetherianSpace (fourierPuncturedLine k).left := by
  have := isNoetherian_of_locallyOfFiniteType (fourierPuncturedLine k).hom
  infer_instance

/-- **The Kummer line is constructible.** It is the image of the character projector on the
constructible module object `kummerPushforward`, the kernel of the cokernel of that projector. -/
theorem isConstructibleModuleObject_kummerLine (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    IsConstructibleModuleObject
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (fourierPuncturedLine k).left)
      (kummerLine k ℓ n hζ₀ χ) := by
  have hS := isConstructibleModuleObject_serre_padicAlgClRingObj ℓ (fourierPuncturedLine k).left
  have := hS.1
  have := hS.2.1
  have hM := isConstructibleModuleObject_kummerPushforward k ℓ n
  have hC := ObjectProperty.prop_cokernel _ (kummerProjector k ℓ n hζ₀ χ).asHom hM hM
  exact (ObjectProperty.prop_kernel _ (cokernel.π _) hM hC).of_iso (Abelian.imageIsoImage _)

/-- **The Kummer line is a bounded constructible complex in degree `0`**, for every character
`χ`. -/
theorem boundedConstructible_kummerLine (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) :
    boundedConstructible
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (fourierPuncturedLine k).left)
      ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)) :=
  boundedConstructible_singleFunctor_zero_obj _ _ (isConstructibleModuleObject_kummerLine k ℓ n hζ₀ χ)

end Langlands.Henniart.Laumon
