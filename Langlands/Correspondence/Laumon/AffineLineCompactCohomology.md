# Compactly supported cohomology of the affine line over a finite field

Laumon 1987 computes the composite of the Fourier–Deligne transform with itself in the proof of
Théorème (1.2.2.1) and Proposition (1.2.2.2), pp. 142–143. The computation rests on two facts about
the compactly supported cohomology of the affine line `A = 𝔸¹_k` over a finite field `k`:

1. for a nontrivial additive character `ψ`, `RΓ_c(A ⊗ k̄, Lψ) = 0` (Laumon (1.1.3.4), p. 139,
   after Deligne, SGA 4½, *Sommes trig.* Théorème 2.7* for `𝔾_a`, p. 187; Laumon uses it, through
   (1.1.3.1), to show that `Rpr'_! L(⟨ , ⟩)` vanishes off the zero section);
2. `RΓ_c(A ⊗ k̄, ℚ_ℓ) = ℚ_ℓ(-1)[-2]`, the case `r = 1` of `Rπ_! ℚ_ℓ = ℚ_ℓ(-r)[-2r]` (Laumon
   p. 143, after SGA 5 VII (1.1)(ii)).

This module states both for the arithmetic coefficients of the module `FourierRealization`. It
also states two implications: the two facts imply `ArithmeticFourierKernelCohomologyStatement` of
that module, and `ArithmeticArtinSchreierWeilComparisonStatement` of that module implies the first
fact. It proves none of these statements.

## Notation

`k` is a finite field, `ℓ` a prime with `ringChar k ≠ ℓ`, and `Λ = Profinite.padicAlgClRingObj ℓ`
the condensed coefficient ring `ℚ̲̄_ℓ`. Complexes on `Spec k` are objects of the ambient derived
category of modules over `Λ` on the pro-étale site of `Spec k`; their arithmetic structure is the
action of `Gal(k̄/k)` that this category records. `A = affineLine k`, with coordinate
`lineCoordinate k` (the module `Traits`).

- **`artinSchreierLine k ℓ ψ`** is the Artin–Schreier sheaf `Lψ(x)` on `A`: weil-conjectures'
  `condensedArtinSchreierSheafOf` for the coordinate `x` and the character
  `condensedFourierCharacter k ℓ ψ` of the module `FourierRealization` (the character `ψ` with
  values in the constant global sections of `Λ`). It is the pullback along `x : A → 𝔸¹_k` of
  weil-conjectures' `condensedArtinSchreierSheaf`, a module over the coefficient ring on `A`.

Compactly supported cohomology `RΓ_c(A ⊗ k̄, -)` with its arithmetic structure is the ambient
compact support pushforward `rightDerivedLowerShriekOfCompactification Λ c` of weil-conjectures
for the compactification `c = affineTraceLineCompactification (Spec k)` of `A → Spec k`: the open
affine chart `A ⊂ ℙ¹_k` followed by the proper structure map `ℙ¹_k → Spec k`.

## The statements

- **`ArtinSchreierLineCompactCohomologyVanishingStatement`**: for every `k`, `ℓ` as above and
  every additive character `ψ : AddChar k (PadicAlgCl ℓ)` with `ψ ≠ 1`, the compact support
  pushforward along `c` of `artinSchreierLine k ℓ ψ`, placed in degree `0` by
  `DerivedCategory.singleFunctor _ 0`, is a zero object.
- **`AffineLineCompactCohomologyStatement`**: for every `k`, `ℓ` as above, the compact support
  pushforward along `c` of the monoidal unit `𝟙_` of the derived category on `A` is isomorphic to
  `(shiftFunctor _ (-2)).obj (tateTwistDerived (Spec k) ℓ (-1))`, weil-conjectures' Tate twist
  `Λ(-1)` on `Spec k` in degree `0`, shifted to degree `2`.

Both are stated with the unrestricted (ambient) compact support pushforward, so they involve no
bounded constructibility. Laumon's first fact is stated for the character `x ↦ ψ(x)` on `A`; the
fibre of `Rpr'_! L(⟨ , ⟩)` at a nonzero point `a` is the case of `x ↦ ψ(ax)`, which follows from it
by the change of coordinate `x ↦ ax`. The second fact identifies the fibre at the origin.

## The reduction

**`ArithmeticFourierKernelCohomologyReductionStatement`** is the implication
`ArtinSchreierLineCompactCohomologyVanishingStatement → AffineLineCompactCohomologyStatement →
ArithmeticFourierKernelCohomologyStatement`, all at the universe `u` of the finite field. This is
Laumon's argument in the proof of Proposition (1.2.2.2), pp. 142–143, for `E = A`. On the triple
product with points `(x, x', x'')`, the tensor product of the two pulled back kernels is the
Artin–Schreier sheaf of `(x + x'') x'`. Its compact support pushforward along
`(x, x', x'') ↦ (x, x'')` vanishes over `x + x'' ≠ 0`: there the coordinate change
`x' ↦ (x + x'') x'` and base change reduce to the first fact. Over the antidiagonal `x'' = -x`
the kernel is trivial, and base change reduces to the second fact.

**`ArtinSchreierLineCompactCohomologyVanishingReductionStatement`** is the implication
`ArithmeticArtinSchreierWeilComparisonStatement → ArtinSchreierLineCompactCohomologyVanishingStatement`,
at the universe `u` of the finite field. This is the form of Laumon (1.1.3.4) and SGA 4½,
*Sommes trig.* Théorème 2.7*, obtained from the Weil-sheaf model. The comparison statement
identifies the geometric fibre of `Lψ(x)`, with its Frobenius structure, with the Weil
Artin–Schreier sheaf `artinSchreier ψ 1` of weil-conjectures. The geometric fibre of the compact
support pushforward is then the compactly supported cohomology of that Weil sheaf, which vanishes
for `ψ ≠ 1`. A module on `Spec k` whose geometric fibre vanishes is zero.
