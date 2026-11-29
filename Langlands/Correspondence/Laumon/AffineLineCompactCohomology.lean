import Langlands.Correspondence.Laumon.FourierRealization

/-!
# Compactly supported cohomology of the affine line over a finite field

For a finite field `k`, a prime `ℓ ≠ char k` and `Λ = ℚ̲̄_ℓ = Profinite.padicAlgClRingObj ℓ`, this
module states the two computations of compactly supported cohomology of `A = 𝔸¹_k` with its
arithmetic structure (an object of the derived category of `Λ`-modules on `Spec k`) that enter
Laumon's computation of the composite Fourier kernel in the proof of Proposition (1.2.2.2)
(Laumon 1987, pp. 142–143):

* for a nontrivial additive character `ψ`, `RΓ_c(A_k̄, Lψ(x)) = 0`
  (`ArtinSchreierLineCompactCohomologyVanishingStatement`; Laumon (1.1.3.4), p. 139, after
  Deligne, SGA 4½, *Sommes trig.* Théorème 2.7* for `𝔾_a`);
* `RΓ_c(A_k̄, Λ) ≅ Λ(-1)[-2]` (`AffineLineCompactCohomologyStatement`; the case `r = 1` of
  `Rπ_! ℚ_ℓ = ℚ_ℓ(-r)[-2r]`, Laumon p. 143, after SGA 5 VII (1.1)(ii)).

Both are computed with the compactification `A ⊂ D = ℙ¹_k` of `A → Spec k`,
weil-conjectures' `affineTraceLineCompactification`. The module also states the reduction of
`ArithmeticFourierKernelCohomologyStatement` to these two computations
(`ArithmeticFourierKernelCohomologyReductionStatement`), and the reduction of the vanishing to the
comparison of the arithmetic Artin–Schreier sheaves with their Weil realizations
(`ArtinSchreierLineCompactCohomologyVanishingReductionStatement`). The statements are not proved
here.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- The Artin–Schreier sheaf `Lψ(x)` on `A = 𝔸¹_k`: weil-conjectures'
`condensedArtinSchreierSheafOf` for the coordinate `x` and the character
`condensedFourierCharacter k ℓ ψ`, a module over the coefficient ring `Λ` on `A`. -/
def artinSchreierLine (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    (ψ : AddChar k (PadicAlgCl ℓ)) :=
  condensedArtinSchreierSheafOf (Profinite.padicAlgClRingObj ℓ) k (affineLine k)
    (condensedFourierCharacter k ℓ ψ) (lineCoordinate k)

/-- **Vanishing of the compactly supported cohomology of a nontrivial Artin–Schreier line**
(Laumon 1987, (1.1.3.4), p. 139, after Deligne, SGA 4½, *Sommes trig.* Théorème 2.7* for
`𝔾_a`; used in the proof of Proposition (1.2.2.2), pp. 142–143). For a nontrivial additive
character `ψ` of the finite field `k`, the compactly supported cohomology `RΓ_c(A_k̄, Lψ(x))` of
the Artin–Schreier sheaf `Lψ(x)` placed in degree `0`, computed with the compactification
`A ⊂ ℙ¹_k`, is zero. -/
def ArtinSchreierLineCompactCohomologyVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    IsZero ((rightDerivedLowerShriekOfCompactification (Profinite.padicAlgClRingObj ℓ)
        (affineTraceLineCompactification (Spec (.of k)))).obj
      ((DerivedCategory.singleFunctor _ 0).obj (artinSchreierLine k ℓ ψ)))

/-- **Compactly supported cohomology of the affine line** (Laumon 1987, proof of Proposition
(1.2.2.2), p. 143, the case `r = 1` of `Rπ_! ℚ_ℓ = ℚ_ℓ(-r)[-2r]`, after SGA 5 VII (1.1)(ii)).
The compactly supported cohomology `RΓ_c(A_k̄, Λ)` of the unit, computed with the
compactification `A ⊂ ℙ¹_k`, is the Tate twist `Λ(-1)` on `Spec k` placed in degree `2`, with its
arithmetic structure. -/
def AffineLineCompactCohomologyStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)],
    Nonempty ((rightDerivedLowerShriekOfCompactification (Profinite.padicAlgClRingObj ℓ)
        (affineTraceLineCompactification (Spec (.of k)))).obj (𝟙_ _) ≅
      (shiftFunctor _ (-2 : ℤ)).obj (tateTwistDerived (Spec (.of k)) ℓ (-1)))

/-- **The composite kernel from the two affine-line computations** (Laumon 1987, proof of
Proposition (1.2.2.2), pp. 142–143). The vanishing `RΓ_c(A_k̄, Lψ(x)) = 0` for `ψ ≠ 1` and the
computation `RΓ_c(A_k̄, Λ) ≅ Λ(-1)[-2]` imply that the convolution of the arithmetic Fourier
kernel with itself is the antidiagonal pushforward of `Λ(-1)[-2]`
(`ArithmeticFourierKernelCohomologyStatement`). -/
def ArithmeticFourierKernelCohomologyReductionStatement : Prop :=
  ArtinSchreierLineCompactCohomologyVanishingStatement.{u} →
    AffineLineCompactCohomologyStatement.{u} → ArithmeticFourierKernelCohomologyStatement.{u}

/-- **The vanishing from the comparison with Weil sheaves** (Laumon 1987, (1.1.3.4), p. 139, after
Deligne, SGA 4½, *Sommes trig.* Théorème 2.7*). The comparison of the arithmetic Artin–Schreier
lines with the Weil Artin–Schreier sheaves of weil-conjectures
(`ArithmeticArtinSchreierWeilComparisonStatement`) implies the vanishing
`ArtinSchreierLineCompactCohomologyVanishingStatement`: the geometric fibre of
`RΓ_c(A_k̄, Lψ(x))` is the compactly supported cohomology of the Weil Artin–Schreier sheaf. -/
def ArtinSchreierLineCompactCohomologyVanishingReductionStatement : Prop :=
  ArithmeticArtinSchreierWeilComparisonStatement.{u} →
    ArtinSchreierLineCompactCohomologyVanishingStatement.{u}

end Langlands.Henniart.Laumon
