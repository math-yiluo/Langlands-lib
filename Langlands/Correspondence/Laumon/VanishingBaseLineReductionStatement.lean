import Langlands.Correspondence.Laumon.LocalFourierBaseChange

/-!
# Twists of vanishing cycles by lines from the base: the reduction to three inputs

`VanishingBaseLineTensorStatement` and `LocalFourierBaseLineTensorStatement` of
`Langlands.Correspondence.Laumon.LocalFourierBaseChange` combine three kinds of facts: twists of
the vanishing cycles by dualizable complexes pulled back from `Spec k`, compatible with a system
of maps on the vanishing cycles; the geometry of the unramified line of a character on the strict
charts; and the commutation of the local Fourier kernels with twisting by a complex from `Spec k`.
This module states each of them separately and states that together they imply the two
statements:

* `VanishingBaseLineSystemStatement`: on every chart over the end trait there is a system of maps
  on the vanishing cycles that is functorial, equivariant and compatible with the coefficient
  changes, with a family of twists of vanishing cycles (`IsVanishingBaseLineSystem`);
* `UnramifiedStrictLineStatement`: the unramified line of `χ` is dualizable, its pullback to
  every strict chart is trivial, and for every trivialization the arithmetic action of `σ'` on
  its special restriction is the scalar `χ(σ')` at the lift of every rational point
  (`specialBaseLineActionScalar`);
* `LocalFourierKernelBaseLineStatement`: the local kernel of `C ⊗ W₀|_η` is the local kernel
  of `C` tensored with the pullback of `W₀`, naturally in `C`;
* `VanishingBaseLineTensorReductionStatement` and `LocalFourierBaseLineTensorReductionStatement`:
  the implications.

Laumon (1987), (2.5.2), printed p. 165; SGA 7 XIII (2.1.1)–(2.1.2), printed pp. 98–100;
Henniart (1988), §4.3.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- **Twists of vanishing cycles by complexes from the base**, the part of
`VanishingBaseLineTensorStatement` before the unramified lines (SGA 7 XIII (2.1.1)–(2.1.2),
Laumon (2.5.2)): on every chart over the end trait of a finite field there is a system `S` of maps
on the chosen vanishing cycles whose maps of inputs are functorial, whose arithmetic action is
equivariant and whose coefficient comparisons are compatible
(`VanishingCyclesMaps.IsFunctorial`, `IsEquivariant`, `IsCoefficientCompatible`), with a family
`θ` of comparisons `Φ(B ⊗ W₀|_X) ⟶ Φ(B) ⊗ Li^* W` that is a system of twists of vanishing cycles
for `S` (`IsVanishingBaseLineSystem`). -/
def VanishingBaseLineSystemStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X : Scheme.{u}) (f : X ⟶ Spec (.of (endRing k))),
    ∃ S : VanishingCyclesMaps (endStrictRingHom k) f,
      S.IsFunctorial ∧ S.IsEquivariant ∧ S.IsCoefficientCompatible ∧
        ∃ θ : VanishingBaseLineTwistFamily f, IsVanishingBaseLineSystem f S θ

section Scalar

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
    Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))

/-- The action of `σ` on the special restriction `Li^* W`, `specialFibreAction`, carried to the
unit object by a trivialization `t : W ≅ 𝟙` of the pulled-back base complex on the strict chart:
the endomorphism `𝟙 ≅ L(s_σ)^* 𝟙 ≅ L(s_σ)^* Li^* 𝟙 ≅ L(s_σ)^* Li^* W ⟶ Li^* W ≅ Li^* 𝟙 ≅ 𝟙` of the
unit of the derived category of the strict special fibre, formed with the unit comparisons of
the monoidal functors `L(s_σ)^*` and `Li^*`. -/
def specialBaseLineActionScalar (t : strictBaseLine f Λ W₀ ≅ 𝟙_ _)
    (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k) :
    𝟙_ (DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
        (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f)))) ⟶ 𝟙_ _ :=
  (Functor.Monoidal.εIso L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).hom ≫
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
      ((Functor.Monoidal.εIso L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧)).hom ≫
        L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).map t.inv) ≫
    specialFibreAction Λ f (chartBaseLine f Λ W₀) σ hσ ≫
    L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).map t.hom ≫
    (Functor.Monoidal.εIso L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧)).inv

end Scalar

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel in
/-- **The unramified line on the strict charts** (design note S4; Laumon (2.5.2), Henniart §4.3).
For an unramified character `χ` of the absolute Galois group of `k((t))` with values in `ℚ̄_ℓ`,
the complex `unramifiedLineComplex ℓ χ` of its arithmetic line on `Spec k` is dualizable. On every
chart over the end trait its pullback `W` to the strict chart is isomorphic to the unit. For every
trivialization `t : W ≅ 𝟙`, every rational point `x₀` of the special fibre and every `σ'` with
restriction `σ = completionRestriction k σ'`, the scalar `specialBaseLineActionScalar` of `σ`
multiplies the stalk cohomology at the lift of `x₀` of every complex `C` on the strict special
fibre by `χ(σ')`: the endomorphism `C ≅ C ⊗ 𝟙 ⟶ C ⊗ 𝟙 ≅ C` it induces acts on every
`H^n` of the stalk complex as `χ(σ')`. -/
def UnramifiedStrictLineStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    (χ : LocalNumerical.ladicUnramifiedCharacters (LaurentSeries k)
      (SeparableClosure (LaurentSeries k)) ℓ),
    IsDualizable (unramifiedLineComplex ℓ χ) ∧
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of (endRing k))),
      Nonempty (strictBaseLine f (Profinite.padicAlgClRingObj ℓ) (unramifiedLineComplex ℓ χ) ≅
        𝟙_ _) ∧
      ∀ (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
        (t : strictBaseLine f (Profinite.padicAlgClRingObj ℓ) (unramifiedLineComplex ℓ χ) ≅ 𝟙_ _)
        (σ' : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k))
        (C : DerivedCategory (CategoryTheory.Mod
          (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
          (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
            (strictChartSpecial (endStrictRingHom k) f)))) (n : ℤ),
        ∀ v, ((DerivedCategory.homologyFunctor _ n).map
          (pointComplexMap (Profinite.padicAlgClRingObj ℓ)
            (L((rationalStrictChartPoint x₀ hx₀)^*⟦Profinite.padicAlgClRingObj ℓ⟧).map
              ((ρ_ C).inv ≫ C ◁ specialBaseLineActionScalar f (Profinite.padicAlgClRingObj ℓ)
                (unramifiedLineComplex ℓ χ) t (completionRestriction k σ')
                (strictRingGalois_comp_endStrictRingHom (completionRestriction k σ')) ≫
                (ρ_ C).hom)))).hom v =
          Profinite.PadicAlgCl.constRingHom ℓ (χ.1 σ' : PadicAlgCl ℓ) • v

/-- **The local Fourier kernels commute with twisting by a complex from the base** (Laumon
(2.5.2); the projection formula for extension by zero along open immersions and the monoidality
of pullback): for every phase `φ` and every complex `W₀` on `Spec k` with coefficients `ℚ̄_ℓ`,
the local kernel of `C ⊗ W₀|_η` is naturally isomorphic to the local kernel of `C` tensored with
the pullback `W₀|_{T ×_k T'}` of `W₀` along the chart. -/
def LocalFourierKernelBaseLineStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)
    (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
      Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of k))))),
    Nonempty (tensorRight (L((puncturedEndToBase k .zero)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
        W₀) ⋙ localFourierKernel ℓ ψ φ ≅
      localFourierKernel ℓ ψ φ ⋙
        tensorRight (chartBaseLine (localFourierChart k) (Profinite.padicAlgClRingObj ℓ) W₀))

/-- **Twists of vanishing cycles from their inputs**: `VanishingBaseLineSystemStatement`
and `UnramifiedStrictLineStatement` imply `VanishingBaseLineTensorStatement`, in the same
universe `u`. -/
def VanishingBaseLineTensorReductionStatement : Prop :=
  VanishingBaseLineSystemStatement.{u} → UnramifiedStrictLineStatement.{u} →
    VanishingBaseLineTensorStatement.{u}

/-- **Twists of the local Fourier transforms from their inputs**:
`VanishingBaseLineSystemStatement`, `UnramifiedStrictLineStatement` and
`LocalFourierKernelBaseLineStatement` imply `LocalFourierBaseLineTensorStatement`, in the same
universe `u`. -/
def LocalFourierBaseLineTensorReductionStatement : Prop :=
  VanishingBaseLineSystemStatement.{u} → UnramifiedStrictLineStatement.{u} →
    LocalFourierKernelBaseLineStatement.{u} → LocalFourierBaseLineTensorStatement.{u}

end Langlands.Henniart.Laumon
