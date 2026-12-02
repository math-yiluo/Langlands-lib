# Integral model of the Fourier kernel on the source affine chart

Let `A` and `A'` be the affine lines over a finite field `k`, and let `D` and `D'` be their
projective completions. Let `ℓ` be a prime different from `char k` and
`ψ : k → ℚ̄_ℓ` a nontrivial additive character. The map `infiniteKernelSourceChart k` is the
standard source affine chart `c : A × D' ↪ D × D'`. The complex
`((extendedFourierKernel k ℓ ψ).obj (𝟙_ _)).obj` is the unshifted extended kernel for the
constant input on `A`.

## Statement

`Langlands.Henniart.Laumon.InfiniteKernelIntegralModelStatement` asks for a finite
extension `E` of `ℚ_ℓ` inside `ℚ̄_ℓ`, an integral coefficient complex `B₀` on
`(A × D')_proét` and an additive character `ψ₀` into the residue field `𝔽_E` of `𝒪_E`.
The residue field is lifted to the universe of the module categories. The statement
includes invertibility of `#k` in that coefficient ring and a witness `c₀ : k` for
which `ψ₀(c₀) − 1` is a unit.

The complex `B₀` is derived complete for the maximal ideal of `𝒪_E` and bounded below by
some integer `d`. Its rationalization
`ℚ̄_ℓ ⊗ᴸ_E (E ⊗ᴸ_{𝒪_E} B₀)` is isomorphic to the pullback along `c` of the unshifted
extended kernel. Under `finiteCoefficientDerivedEquivalence`, the reduction
`𝔽_E ⊗ᴸ_{𝒪_E} B₀` is isomorphic to the image under `comparisonUpperStar` of the étale
sheaf `infiniteFourierTorsionKernel k (ULift 𝔽_E) ψ₀`, placed in degree zero.

## Source and mathematical origin

The statement isolates the coefficient step in G. Laumon, *Transformation de Fourier,
constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65
(1987), Théorème (1.3.1.2), p. 146, and the proof of Proposition (2.3.3.1)(i), p. 161.
It relates the `ℓ`-adic kernel used there to the torsion kernel of N. Katz and
G. Laumon, *Transformation de Fourier et majoration de sommes exponentielles*,
Publ. Math. IHÉS 62 (1985), §2.4, especially Lemme (2.4.2) and Théorème (2.4.4).
The character takes values in roots of unity of order dividing `char k`, so it
can be defined over a finite coefficient field and lifted into its integers.
Since `char k` is prime to `ℓ`, reduction preserves nontriviality. The character
summand of the finite Artin–Schreier cover gives the integral sheaf on `A × A'`.
Extension by zero gives its model on `A × D'`. Derived completeness and the
finite-coefficient comparison in the statement express this construction in
the pro-étale coefficient categories.
