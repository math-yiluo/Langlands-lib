import Langlands.Correspondence.Laumon.FourierRanks

/-!
# Three properties of the local monodromy at `∞` of a complex on the affine line

Laumon 1987, (2.1.2.8), p. 154, and the proof of Proposition (2.3.1.1), pp. 158–159. For a
bounded constructible complex `K` on the affine line `A` over a finite field `k`, the module
`Langlands.Correspondence.Laumon.FourierRanks` defines the local monodromy
`infinityMonodromy k ℓ K n = (𝓗ⁿK)_{η_∞}` at the end `∞` of `A`. This module states three of its
properties used in the proofs of the conductor formulas and of the lissity criterion of that
module:

* `PerverseInfinityDegreeStatement`: for `K` with perverse Weil realization, only the degree `-1`
  contributes at `∞`;
* `InfinitySlopeBaseChangeStatement`: the dimensions of the slope summands at `∞` do not change
  under a finite extension of the constant field;
* `InfinityKernelLineStatement`: for `ψ ≠ 1`, the local monodromies at `∞` of the Fourier
  kernels `Lψ(a x)` are character lines depending additively on `a`, of Swan conductor `1` for
  `a ≠ 0`.

The statements are not proved here.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- **Only degree `-1` contributes at `∞` for a perverse complex.** Let `K` be a bounded
constructible complex on `A` whose Weil realization is perverse. Then `𝓗ⁿK = 0` for `n ∉ {-1, 0}`
and `𝓗⁰K` is supported at finitely many closed points, so for every `n ≠ -1` the local monodromy
`(𝓗ⁿK)_{η_∞}` at `∞` is zero. -/
def PerverseInfinityDegreeStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
    (letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) →
    ∀ n : ℤ, n ≠ -1 → Module.finrank (PadicAlgCl ℓ) (infinityMonodromy k ℓ K n) = 0

/-- **Slopes at `∞` under a finite extension of the constants.** For a finite extension `k₁` of
`k` and a complex `K` on `A` with pullback `K_{k₁}` to `A_{k₁}`, the slope-`μ` summand of
`(𝓗ⁿK_{k₁})_{η_∞}`, computed over `k₁((1/x))`, has the same dimension as that of `(𝓗ⁿK)_{η_∞}`,
computed over `k((1/x))`. The extension `k₁((1/x)) / k((1/x))` is unramified, so its absolute
Galois group is an open subgroup containing the whole inertia group, with the same upper
ramification groups (Laumon (2.1.1), p. 151), and the monodromy of `𝓗ⁿK_{k₁}` is the
restriction of that of `𝓗ⁿK`. -/
def InfinitySlopeBaseChangeStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) (μ : ℝ),
    Module.finrank (PadicAlgCl ℓ) (slopeSummand (MonoidHom.id _)
        (infinityMonodromy k₁ ℓ (fourierBaseChange k ℓ k₁ K) n) μ) =
      Module.finrank (PadicAlgCl ℓ) (slopeSummand (MonoidHom.id _) (infinityMonodromy k ℓ K n) μ)

/-- **The Fourier kernels at `∞` are lines of Swan conductor one** (Laumon (2.1.2.8), p. 154).
For a nontrivial additive character `ψ` of `k`, the local monodromies at `∞` of the kernels
`Lψ(a x)` on `A` (the sheaves `fourierFibreKernel k ℓ ψ a`, in degree `0`), `a ∈ k`, are the lines
`ladicCharacterLine (χ a)` of characters `χ a` of `Gal(k((1/x))^sep/k((1/x)))` that depend
additively on `a`, `χ (a + b) = χ a · χ b`, and have Swan conductor `1` for `a ≠ 0`: in the
coordinate `t = 1/x` the function `a x = a/t` has a pole of order one at `t = 0`. In particular
`χ a · (χ b)⁻¹ = χ (a - b)` has Swan conductor `1` for `a ≠ b`. -/
def InfinityKernelLineStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∃ χ : k → (Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k) →* (PadicAlgCl ℓ)ˣ),
      (∀ a b : k, χ (a + b) = χ a * χ b) ∧
      (∀ a : k, Nonempty (FiniteRepresentation.Equiv
        (infinityMonodromy k ℓ (fourierFibreKernel k ℓ ψ a) 0) (ladicCharacterLine (χ a)))) ∧
      ∀ a : k, a ≠ 0 → ladicSwan (MonoidHom.id _) (ladicCharacterLine (χ a)) = 1

end Langlands.Henniart.Laumon
