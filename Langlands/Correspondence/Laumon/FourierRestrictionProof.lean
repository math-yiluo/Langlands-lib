import Langlands.Correspondence.Laumon.FourierRealization

/-!
# Restriction of the arithmetic Fourier transform: proof

This module proves `ArithmeticFourierRestrictionStatement`. The bounded constructible transform
`boundedConstructibleArithmeticFourier k ℓ ψ` is built from the restrictions to bounded
constructible complexes of the derived pullback, of the tensor product with the kernel, of the
compact support pushforward and of the shift; each of these commutes with the inclusion of
bounded constructible complexes into the derived category. Composing the four compatibilities
identifies it with the ambient transform `ambientArithmeticFourier k ℓ ψ` restricted to bounded
constructible complexes (`boundedConstructibleArithmeticFourierCompatibility`). The ambient
transform is written with the structure morphism `pr₁ ≫ π ≫ Spec(id_k)` of `A × A'` over
`Spec k` and the arithmetic kernel with `pr₁ ≫ π`; `Spec(id_k) = 𝟙` matches them
(`ambientArithmeticFourier_eq`).

For an open immersion `j : U ↪ X`, the extension by zero on bounded constructible complexes is
the restriction of the ambient compact support pushforward for the compactification of `j` with
identity proper part (`boundedConstructibleOpenImmersionLowerShriekCompactificationCompatibility`).
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- The Fourier kernel `condensedFourierKernel Λ k₀ π π' ψ f` on `V ×_S V'` depends on the
structure morphism `V ×_S V' → Spec k₀` only through that morphism: two equal structure
morphisms give the same kernel. -/
theorem condensedFourierKernel_congr_over
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (k₀ : Type u) [Field k₀] [Fintype k₀] {S V V' : Scheme.{u}} (π : V ⟶ S) (π' : V' ⟶ S)
    {a b : pullback π π' ⟶ Spec (.of k₀)} (h : a = b)
    (ψ : AddChar k₀ (MonObj.Γ Λ)) (f : Γ(pullback π π', ⊤)) :
    (letI : (pullback π π').Over (Spec (.of k₀)) := ⟨a⟩;
      condensedFourierKernel Λ k₀ π π' ψ f) =
      (letI : (pullback π π').Over (Spec (.of k₀)) := ⟨b⟩;
        condensedFourierKernel Λ k₀ π π' ψ f) := by
  subst h
  rfl

section ZeroExtension

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

/-- For an open immersion `j : U ↪ X` of separated schemes of finite type over a field `k` of
prime characteristic `p ≠ ℓ`, the extension by
zero `j_!` on bounded constructible `ℚ̄_ℓ`-complexes is the restriction of the ambient compact
support pushforward `Rj_!` computed with the compactification
`Compactification.ofIsOpenImmersion j.left` (open part `j`, proper part the identity of `X`):
`j_!` is `j_! ⋙ R(𝟙 X)_*` up to `R(𝟙 X)_* ≅ 𝟭` (`boundedConstructibleLowerStarId`), and the
latter is `boundedConstructibleLowerShriekOfCompactification` for that compactification. -/
def boundedConstructibleOpenImmersionLowerShriekCompactificationCompatibility
    {U X : Over (Spec (.of k))}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (j : U ⟶ X) [IsOpenImmersion j.left] :
    boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ j ⋙
        (boundedConstructible _).ι ≅
      (boundedConstructible _).ι ⋙
        Rf_!(Compactification.ofIsOpenImmersion j.left)⟦Profinite.padicAlgClRingObj ℓ⟧ :=
  Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (boundedConstructibleOpenImmersionLowerShriek _ ℓ j)
          (boundedConstructibleLowerStarId ℓ X) ≪≫ Functor.rightUnitor _).symm
      (boundedConstructible _).ι ≪≫
    boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ
      (Compactification.ofIsOpenImmersion j.left)

end ZeroExtension

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The ambient arithmetic Fourier transform unfolded: derived pullback along the first
projection, tensor product with the arithmetic kernel `arithmeticFourierKernel k ℓ ψ`, compact
support pushforward along the second projection for `fourierProjectionCompactification k`, and
shift by `1`. -/
theorem ambientArithmeticFourier_eq (ψ : AddChar k (PadicAlgCl ℓ)) :
    ambientArithmeticFourier k ℓ ψ =
      L((CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) (fourierFirstProjection k).left)) ⋙
        tensorRight (arithmeticFourierKernel k ℓ ψ).obj ⋙
        Rf_!(fourierProjectionCompactification k)⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙
        shiftFunctor _ (1 : ℤ) := by
  unfold ambientArithmeticFourier condensedFieldFourierTransform condensedAffineFourierTransform
    condensedFourierTransform
  have h1 : ((Fintype.card PUnit.{u + 1} : ℕ) : ℤ) = 1 := by simp
  rw [h1]
  congr 4
  have h : pullback.fst (𝔸(PUnit.{u + 1}; Spec (.of k)) ↘ Spec (.of k))
        (𝔸(PUnit.{u + 1}; Spec (.of k)) ↘ Spec (.of k)) ≫
      (𝔸(PUnit.{u + 1}; Spec (.of k)) ↘ Spec (.of k)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k k)) =
      pullback.fst (affineLine k ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) ≫
        (affineLine k ↘ Spec (.of k)) := by
    simp only [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  exact congrArg (DerivedCategory.singleFunctor _ 0).obj
    (condensedFourierKernel_congr_over (Profinite.padicAlgClRingObj ℓ) k _ _ h _ _)

/-- The arithmetic Fourier transform on bounded constructible complexes is the restriction of
the ambient transform: the composite of the compatibilities of the shift, of the compact support
pushforward (`boundedConstructibleLowerShriekOfCompactificationCompatibility`), of the tensor
product with the kernel (the inclusion of bounded constructible complexes is monoidal), and of
the derived pullback (`boundedConstructibleUpperStarCompatibility`) with the inclusions. -/
def boundedConstructibleArithmeticFourierCompatibility (ψ : AddChar k (PadicAlgCl ℓ)) :
    boundedConstructibleArithmeticFourier k ℓ ψ ⋙ (boundedConstructible _).ι ≅
      (boundedConstructible _).ι ⋙ ambientArithmeticFourier k ℓ ψ :=
  Functor.isoWhiskerLeft
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (fourierFirstProjection k) ⋙
        tensorRight (arithmeticFourierKernel k ℓ ψ) ⋙
        boundedConstructibleLowerShriekOfCompactification ℓ (f := fourierSecondProjection k)
          (fourierProjectionCompactification k))
      ((boundedConstructible _).ι.commShiftIso (1 : ℤ)) ≪≫
    Functor.isoWhiskerLeft
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (fourierFirstProjection k) ⋙
        tensorRight (arithmeticFourierKernel k ℓ ψ))
      (Functor.isoWhiskerRight
        (boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ
          (f := fourierSecondProjection k) (fourierProjectionCompactification k))
        (shiftFunctor _ (1 : ℤ))) ≪≫
    Functor.isoWhiskerLeft
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (fourierFirstProjection k))
      (Functor.isoWhiskerRight
        (Functor.Monoidal.commTensorRight (boundedConstructible _).ι
          (arithmeticFourierKernel k ℓ ψ)).symm
        (Rf_!(fourierProjectionCompactification k)⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙
          shiftFunctor _ (1 : ℤ))) ≪≫
    Functor.isoWhiskerRight
      (boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ
        (fourierFirstProjection k))
      (tensorRight (arithmeticFourierKernel k ℓ ψ).obj ⋙
        Rf_!(fourierProjectionCompactification k)⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙
        shiftFunctor _ (1 : ℤ)) ≪≫
    Functor.isoWhiskerLeft (boundedConstructible _).ι
      (eqToIso (ambientArithmeticFourier_eq k ℓ ψ).symm)

/-- **Restriction of the arithmetic Fourier transform.** `ArithmeticFourierRestrictionStatement`
holds. -/
theorem arithmeticFourierRestriction : ArithmeticFourierRestrictionStatement.{u} := by
  intro k _ _ ℓ _ _ ψ
  refine ⟨fun K => ?_, ⟨boundedConstructibleArithmeticFourierCompatibility k ℓ ψ⟩,
    fun U _ _ _ j _ => ⟨?_⟩⟩
  · exact (boundedConstructible _).prop_of_iso
      ((boundedConstructibleArithmeticFourierCompatibility k ℓ ψ).app K)
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).property
  · exact Functor.isoWhiskerLeft _ (boundedConstructibleArithmeticFourierCompatibility k ℓ ψ) ≪≫
      Functor.isoWhiskerRight
        (boundedConstructibleOpenImmersionLowerShriekCompactificationCompatibility ℓ j)
        (ambientArithmeticFourier k ℓ ψ)

end Langlands.Henniart.Laumon
