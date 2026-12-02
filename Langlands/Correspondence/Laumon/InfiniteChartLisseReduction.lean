import Langlands.Correspondence.Laumon.InfiniteChartAcyclicityInputs

/-!
# Vanishing over the lisse locus at infinity from the constant coefficient case

`Langlands.Henniart.Laumon.InfiniteFourierLisseVanishingStatement` asks that the vanishing cycles
of the extended kernel `B̄_K[1]` on the chart at `∞'` vanish on `U × s̄_∞'` for every open `U ⊆ A`
on which the cohomology sheaves of `K` are lisse. This file states the case `K = ℚ̄_ℓ`, `U = A`,
and the reduction of the general statement to that case. The case `K = ℚ̄_ℓ` is the local
acyclicity, at the points of `A × ∞'`, of the second projection relative to the extension by zero
of `Lψ(xx')`; Katz–Laumon 1985, Théorème (2.4.4), printed p. 160, prove the universal strong
local acyclicity of the projection `ℙ¹ × 𝔸¹ → ℙ¹`, that is `A × D' → D'`, relative to the
extension by zero of `Lψ(xy)` to `A × D'`, with finite coefficients.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- **The vanishing cycles of the kernel at infinity vanish on `A × s̄_∞'` for the constant
coefficient** (Katz–Laumon 1985, Théorème (2.4.4), printed p. 160; Laumon 1987, Théorème
(1.3.1.2) and Remarque (1.3.1.3), printed p. 146). Let `k` be a finite field, `ℓ ≠ char k` a prime
and `ψ : k → ℚ̄_ℓ` a
nontrivial character. For the unit `ℚ̄_ℓ` of the bounded constructible complexes on the affine
line `A`, the pullback of the vanishing cycles of the extended kernel on the chart at `∞'` to the
open `A × s̄_∞'` of the special fibre is zero. -/
def InfiniteFourierUnitVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    IsZero (L(((infiniteFourierLisseSpecialOpen k ⊤).ι)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      (infiniteFourierChartVanishingCycles ℓ ψ
        (𝟙_ (Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧))))

/-- **Reduction of the vanishing over the lisse locus to the constant coefficient**:
`InfiniteFourierUnitVanishingStatement` implies `InfiniteFourierLisseVanishingStatement`. -/
def InfiniteFourierLisseVanishingReductionStatement : Prop :=
  InfiniteFourierUnitVanishingStatement.{u} → InfiniteFourierLisseVanishingStatement.{u}

end Langlands.Henniart.Laumon
