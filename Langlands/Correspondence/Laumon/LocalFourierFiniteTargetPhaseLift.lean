import Langlands.Correspondence.Laumon.FourierEndFunctors
import Langlands.Correspondence.Laumon.LocalFourierComparison
import Langlands.Correspondence.Laumon.TameFourier

/-!
# The phase at infinity of the transform at a finite point, as a lisse lift

Laumon (1987), (2.3.2), printed pp. 159–160, compares the vanishing cycles at a finite point
`s'` of the dual line of the Fourier transform `K' = 𝓕ψ(K)` of a perverse complex `K` on the
affine line `A` with the vanishing cycles of the global kernel. Proposition (2.3.2.1) (iii),
printed p. 160, gives, functorially in `K`, an isomorphism of representations of the
decomposition group at `s'` between `R⁻¹Φ_{s'}(K')` and the vanishing cycles of the kernel at
the single point `(∞, s')`: only the point at infinity of `A` contributes. Lemme (2.4.2.1) (ii),
printed p. 162, identifies that term at `s' = 0'` with the local Fourier transform
`F^(∞,0')(V)` of the module `V` with `K|η_∞ ≅ V[1]`. For a perverse `K` the restriction of `K`
to the punctured trait at infinity is `𝓗⁻¹(K)|η_∞` placed in degree `-1`, so `V = 𝓗⁻¹(K)|η_∞`.
When the stalk of `K'` at `0'` vanishes, the specialization triangle of (2.3.2) identifies
`R⁻¹Φ_{0'}(K')` with the restriction `𝓗⁻¹(K')|η_{0'}`.

This module states the resulting comparison as a lisse lift (`IsLocalFourierLisseLift`), natural
in the input: `LocalFourierFiniteTargetPhaseLiftStatement`. Both lines are the line
`fourierLine k`: the source end `∞` is the end `.dualInfinity`, the target point `0'` is the end
`.zero`, and the stalk at `0'` is the derived pullback along the origin `fourierOrigin k`. Laumon
uses the comparison in (2.5.6), printed p. 169, first display, for `K = 𝓕ψ(j_!F[1])` with `F`
lisse on `𝔾_m` and tame at `∞`; there `𝓕ψ(K) ≅ a^*(j_!F[1])(-1)` by the inversion formula, and
its stalk at the origin is zero.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **The phase at infinity of the transform at a finite point, as a lisse lift** (Laumon (1987),
(2.3.2) and Proposition (2.3.2.1) (iii), printed pp. 159–160, and Lemme (2.4.2.1) (ii), printed
p. 162). Let `ψ ≠ 1`, `S` a compatible system and `K` a functor to bounded constructible
complexes on the affine line. Assume that every `K X` is perverse and that the stalk at the
origin of its transform `𝓕ψ(K X)` vanishes. Then `X ↦ 𝓗⁻¹(𝓕ψ(K X))|η₀` lifts the local Fourier
transform `F^(∞,0')` on the inputs `X ↦ 𝓗⁻¹(K X)|η_∞`. -/
def LocalFourierFiniteTargetPhaseLiftStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ (S : LocalFourierSystem k)
    (C : Type v) [Category.{w} C]
    (K : C ⥤ Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
    (∀ X : C, letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj (K.obj X))) →
    (∀ X : C, IsZero ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
      (fourierOrigin k)).obj ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (K.obj X)))) →
    IsLocalFourierLisseLift ℓ ψ .infinityZero S
      (K ⋙ lineEndCohomologyFunctor k ℓ .dualInfinity (-1))
      (K ⋙ boundedConstructibleArithmeticFourier k ℓ ψ ⋙
        lineEndCohomologyFunctor k ℓ .zero (-1))

end Langlands.Henniart.Laumon
