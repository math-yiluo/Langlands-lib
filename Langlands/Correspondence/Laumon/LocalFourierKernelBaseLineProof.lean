import Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement
import Langlands.AlgebraicGeometry.ProEtaleTensorRightCommutation

/-!
# The local Fourier kernels commute with twisting by a complex from the base

Proof of `LocalFourierKernelBaseLineStatement` (Laumon 1987, (2.5.2), printed p. 165): for a
complex `W₀` on `Spec k` and a phase `φ`, the local kernel `K = localFourierKernel ℓ ψ φ`
satisfies `K(C ⊗ W₀|_η) ≅ K(C) ⊗ W₀|_{T ×_k T'}` naturally in the complex `C` on the punctured
trait `η`.

Write `j : η → T` for `puncturedEndToTrait k .zero`, `i : U_φ → T ×_k T'` for `φ.inclusion k`,
`p = i ≫ localFourierSource k : U_φ → T`, `b = endTraitBase k : T → Spec k` and
`P = Lκ^* Lψ(xx')` for the pulled back Artin–Schreier factor. By definition
`K = D(j_!) ⋙ Lp^* ⋙ (- ⊗ P) ⋙ D(i_!)`. The isomorphism `localFourierKernelBaseLineIso` moves
the twist past the four steps in turn and pastes the four commutation squares with
`Langlands.ProEtale.commIsoComp`:

1. `D(j_!)(C ⊗ Lj^*(W₀|_T)) ≅ D(j_!) C ⊗ W₀|_T`, the projection formula along `j`, after
   identifying `W₀|_η = L(j ≫ b)^* W₀` with `Lj^*(Lb^* W₀)` (`puncturedEndToTrait_comp_endTraitBase`);
2. `Lp^*(M ⊗ W₀|_T) ≅ Lp^* M ⊗ Li^*(W₀|_{T ×_k T'})`, the monoidal structure of `Lp^*`, after
   identifying `Lp^*(Lb^* W₀)` with `Li^*(L(localFourierChart k ≫ b)^* W₀)`: both are pullbacks of
   `W₀` along the two equal composites `U_φ → Spec k` (`localFourierBaseLineDomainIso`, from the
   pullback square defining `T ×_k T'`);
3. `(M ⊗ A) ⊗ P ≅ (M ⊗ P) ⊗ A`, the associator and the braiding
   `DerivedCategory.braidedCategory'` of the derived tensor product on `U_φ`;
4. `D(i_!)(M ⊗ Li^*(W₀|_{T ×_k T'})) ≅ D(i_!) M ⊗ W₀|_{T ×_k T'}`, the projection formula
   along `i`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.ProEtale
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- The structure map of the punctured end trait to `Spec k` factors through the end trait. -/
theorem puncturedEndToTrait_comp_endTraitBase (k : Type u) [Field k] (e : FourierEnd) :
    puncturedEndToTrait k e ≫ endTraitBase k = puncturedEndToBase k e := by
  rw [puncturedEndToTrait, endTraitBase, puncturedEndToBase, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]

/-- On the open `U_φ` of `T ×_k T'`, the two composites to `Spec k`, through the target trait and
through the source trait, agree. -/
theorem LocalFourierPhase.inclusion_comp_chart_comp_base (k : Type u) [Field k]
    (φ : LocalFourierPhase) :
    φ.inclusion k ≫ localFourierChart k ≫ endTraitBase k =
      (φ.inclusion k ≫ localFourierSource k) ≫ endTraitBase k := by
  rw [Category.assoc]
  exact congrArg (φ.inclusion k ≫ ·) pullback.condition.symm

section Kernel

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)
  (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
      Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of k)))))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The pullback of `W₀|_T` to `U_φ` along the source is the pullback of `W₀|_{T ×_k T'}`. -/
def localFourierBaseLineDomainIso :
    L((φ.inclusion k ≫ localFourierSource k)^*⟦Λ⟧).obj (L((endTraitBase k)^*⟦Λ⟧).obj W₀) ≅
      L((φ.inclusion k)^*⟦Λ⟧).obj (chartBaseLine (localFourierChart k) Λ W₀) :=
  ((leftDerivedUpperStarComp Λ (φ.inclusion k ≫ localFourierSource k) (endTraitBase k)).app
      W₀).symm ≪≫
    (leftDerivedUpperStarCompOfEq Λ (LocalFourierPhase.inclusion_comp_chart_comp_base k φ)).app W₀

/-- `(M ⊗ A) ⊗ B ≅ (M ⊗ B) ⊗ A` on `U_φ`, naturally in `M`, by the braiding
`DerivedCategory.braidedCategory'` of the derived tensor product. -/
def localFourierDomainBraidingIso
    (A B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (φ.domain k))
      Ab.{u + 1}) (condensedRingObj Λ (φ.domain k)))) :
    tensorRight A ⋙ tensorRight B ≅ tensorRight B ⋙ tensorRight A :=
  letI := DerivedCategory.braidedCategory' (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (φ.domain k)) Ab.{u + 1}) (condensedRingObj Λ (φ.domain k)))
  tensorRightBraidingIso A B

/-- **The local Fourier kernel commutes with twisting by `W₀`**: the natural isomorphism
`K(C ⊗ W₀|_η) ≅ K(C) ⊗ W₀|_{T ×_k T'}`, pasted from the projection formula along the
punctured trait, the monoidality of the pullback to `U_φ`, the braiding on `U_φ` and the
projection formula along `U_φ → T ×_k T'`. -/
def localFourierKernelBaseLineIso :
    tensorRight (L((puncturedEndToBase k .zero)^*⟦Λ⟧).obj W₀) ⋙ localFourierKernel ℓ ψ φ ≅
      localFourierKernel ℓ ψ φ ⋙ tensorRight (chartBaseLine (localFourierChart k) Λ W₀) :=
  commIsoComp
    (openImmersionProjectionNatIsoOfIso Λ (puncturedEndToTrait k .zero)
      ((leftDerivedUpperStarCompOfEq Λ (puncturedEndToTrait_comp_endTraitBase k .zero)).app
        W₀).symm)
    (commIsoComp
      (leftDerivedUpperStarTensorRightIso Λ (φ.inclusion k ≫ localFourierSource k)
        (localFourierBaseLineDomainIso ℓ φ W₀))
      (commIsoComp
        (localFourierDomainBraidingIso ℓ φ _ _)
        (openImmersionProjectionNatIso Λ (φ.inclusion k) _)))

end Kernel

/-- **The local Fourier kernels commute with twisting by a complex from the base** (Laumon
(1987), (2.5.2)): `LocalFourierKernelBaseLineStatement`, by `localFourierKernelBaseLineIso`. -/
theorem localFourierKernelBaseLine : LocalFourierKernelBaseLineStatement.{u} := by
  intro k _ _ ℓ _ _ ψ φ W₀
  exact ⟨localFourierKernelBaseLineIso ℓ ψ φ W₀⟩

end Langlands.Henniart.Laumon
