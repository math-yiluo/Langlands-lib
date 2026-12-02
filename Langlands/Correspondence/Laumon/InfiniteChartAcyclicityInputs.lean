import Langlands.Correspondence.Laumon.KernelAcyclicity

/-!
# The inputs of the acyclicity statement on the chart at infinity

`Langlands.Henniart.Laumon.InfiniteFourierChartAcyclicityStatement` has three parts: the
universal local acyclicity of the torsion kernel (Katz–Laumon 1985, Théorème (2.4.1)), the
vanishing of the special restriction of the extended kernel at `∞'`, and the vanishing of the
vanishing cycles of the extended kernel on `U × s̄_∞'` for an open `U` on which the input is lisse
(Laumon 1987, (2.3.3.1)(i)). This file states the first and the third part as separate
propositions, and the reduction of the whole statement to them; the second part needs no
input.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- **Universal local acyclicity of the torsion kernel at infinity, for every finite field**
(Katz–Laumon 1985, Théorème (2.4.1), pp. 156–159): `InfiniteFourierTorsionAcyclicity k` holds
for every finite field `k`. -/
def InfiniteFourierTorsionAcyclicityStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k], InfiniteFourierTorsionAcyclicity k

/-- **The vanishing cycles of the kernel at infinity vanish over the lisse locus** (Laumon 1987,
(2.3.3.1)(i), p. 161; Katz–Laumon 1985, Théorème (2.4.4), pp. 159–160). Let `k` be a finite
field, `ℓ ≠ char k` a prime, `ψ : k → ℚ̄_ℓ` a nontrivial character and `K` a bounded
constructible complex on the affine line `A`. For every open `U ⊆ A` on which all cohomology
sheaves of `K` are lisse, the pullback of the vanishing cycles of the extended kernel on the
chart at `∞'` to the open `U × s̄_∞'` of the special fibre is zero. -/
def InfiniteFourierLisseVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∀ (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
      (U : (fourierLine k).left.Opens),
      (∀ n : ℤ, IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj
        (curveCohomologySheaf ℓ (fourierLine k).left K n))) →
      IsZero (L(((infiniteFourierLisseSpecialOpen k U).ι)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
        (infiniteFourierChartVanishingCycles ℓ ψ K))

/-- **Reduction of the acyclicity statement at infinity to its two inputs**:
`InfiniteFourierTorsionAcyclicityStatement` and `InfiniteFourierLisseVanishingStatement` imply
`InfiniteFourierChartAcyclicityStatement`. The remaining part, the vanishing of the special
restriction of the extended kernel at `∞'`, holds for every character. -/
def InfiniteFourierChartAcyclicityReductionStatement : Prop :=
  InfiniteFourierTorsionAcyclicityStatement.{u} → InfiniteFourierLisseVanishingStatement.{u} →
    InfiniteFourierChartAcyclicityStatement.{u}

end Langlands.Henniart.Laumon
