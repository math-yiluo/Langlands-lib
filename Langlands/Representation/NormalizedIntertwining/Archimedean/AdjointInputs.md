# The two inputs of the adjoint property of the archimedean normalized intertwining operators

This module states the propositions `UnnormalizedAdjointStatement` and
`UnitaryPairFactorConjugationStatement`, and the proposition `AdjointReductionStatement` that
together they imply `AdjointStatement` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.Adjoint`). It proves none of the
three. The notation is that of the modules `Basic`, `NormalizingFactor`, `Normalized` and
`Adjoint` of `Langlands/Representation/NormalizedIntertwining/Archimedean/`, whose definitions
are used unchanged. The module `Langlands.Representation.NormalizedIntertwining.AdjointInputs`
states the same split for `GL_N` over a p-adic field.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, printed p. 607 (PDF page = printed page − 603): `r(σ, π, s)` is the product
  over `(i, j) ∈ inv(σ)` of `L(s_i - s_j, π_i × π̌_j) (L(1 + s_i - s_j, π_i × π̌_j)
  ε(s_i - s_j, π_i × π̌_j, ψ))⁻¹`, at an archimedean place the factors of the Langlands
  parameters, `N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)`, and property (4) gives the adjoint of
  `N(σ, π, s)`. Printed p. 608: "Le (4) est immédiat". `AdjointStatement` takes the
  sesquilinear reading of (4), explained in `Adjoint.md`: for the pairings of the compact
  pictures built from invariant Hermitian forms, the adjoint of `N(σ, π, s)` is
  `N(σ⁻¹, σπ, −σs̄)`.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986, end of the proof in §XIV.5, top of printed p. 543 (PDF
  p. 557): in the setting of that section (a linear connected reductive group with compact
  center, a parabolic subgroup `S = MAN` with `dim A = 1`, a unitary representation `σ` of
  `M`), the argument uses `A(S : S̄ : σ : ν) = A(S̄ : S : σ : −ν̄)*`
  for the standard intertwining operators `A(S' : S : σ : ν) F(x) = ∫_{N̄ ∩ N'} F(x n̄) dn̄`
  (defined at printed p. 175, (7.16)), adjoints taken for the unitary structure of the induced
  representations. This is the archimedean form of the adjoint of the unnormalized operators:
  the adjoint of the integral for `S → S'` at `ν` is the integral for `S' → S` at `−ν̄`.
- F. Shahidi, *Local coefficients and normalization of intertwining operators for GL(n)*,
  Compositio Math. 48 (1983), introduction, printed p. 271 (PDF p. 1): the normalized operators
  of Langlands are conjectured to be unitary on the unitary axis and to satisfy a functional
  equation, and "for real groups these are verified by J. Arthur". The proof of its Theorem 3.1
  (b), printed p. 289, for non-archimedean `F`, splits the adjoint of the normalized operators
  into the adjoint of the unnormalized ones and the conjugation of the `L`-factors of unitary
  pairs, the split followed here.
- J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §3 (PDF page = printed page + 9):
  (3.4.4), printed p. 15, and (3.6.6), printed p. 17, give the dependence
  `ε_L(V, ψ_a) = (det V)(a) ε_L(V, ψ)` of the local constants on the additive character
  `ψ_a(x) = ψ(a x)`; (3.6.7)–(3.6.9), printed p. 17, give `ε_L(V, ψ) ε_L(V*, ψ⁻¹) = 1`,
  `ε_L(V, ψ) ε_L(V*, ψ) = (det V)(−1)` and `|ε_L(V, ψ)| = 1` for unitary `V`.
- A. W. Knapp, *Local Langlands correspondence: the archimedean case*, in *Motives*, Proc.
  Sympos. Pure Math. 55, Part 2 (1994), (3.1)–(3.5) and Theorem 2, printed pp. 401–403 (PDF
  page = printed page + 10): the Weil group parameters of `GL_n(ℝ)`, the association (3.5) of
  representations to them, and Theorem 2 (printed p. 403): (3.5) is a bijection between
  equivalence classes of `n`-dimensional semisimple representations of `W_ℝ` and of
  irreducible admissible representations of `GL_n(ℝ)`, with the order (2.5) of printed p. 400;
  for `GL_n(ℂ)`, Theorem 4 (c), printed p. 405, and (4.5) with Theorem 5, printed p. 406: the
  parameter is a multiset of characters of `ℂˣ`, determined by the representation.

## `UnnormalizedAdjointFor` and `UnnormalizedAdjointStatement`

`UnnormalizedAdjointFor F` concerns a Haar measure `μ_F` on `F`, a block shape `B` of `N`,
irreducible admissible blocks `π_i` (`Block.IsIrreducibleAdmissible`) with forms
`h_i : InvariantPositiveForm (π i).gkRep` that are skew under the action `gkLie` of every real
matrix `X ∈ 𝔤𝔩_{N_i}(F)`, a permutation `σ` of the blocks, sesquilinear forms `H₀` and `H` on
the functions on the block Levis of `B` and of `σB = permutedShape B σ`, and a Haar measure `μ`
on `K = unitaryCompact F N`. The forms are prescribed on the products `kFiniteProduct` of
`K`-finite vectors exactly as in `AdjointFor`: `H₀(⊗ v_i, ⊗ w_i) = ∏_i h_i(v_i, w_i)` and
`H(⊗ v_i, ⊗ w_i) = ∏_i h_{σ⁻¹ i}(v_i, w_i)`.

The conclusion is that some real `c` has the following property. For every `s ∈ ℂ^m` with
`c < Re(s_i − s_j)` for all `(i, j) ∈ permutationInversions B.length σ`, every
`A : I(π, s) → I(σπ, σs)` with `IsIntertwiningIntegral μF σ π s A` and every
`A' : I(σπ, −σs̄) → I(π, −s̄)` with `IsIntertwiningIntegral μF σ⁻¹ (σπ) (−σs̄) A'` (for the
shape `σB`), and all `K`-finite `f ∈ I(π, s)` and `g ∈ I(σπ, −σs̄)` such that at every
`k ∈ K` the four slices `f(k)`, `(A' g)(k)` (for the shape `B`), `(A f)(k)` and `g(k)` (for the
shape `σB`) lie in `kFiniteLeviProduct`,

`∫_K H(g(k), (A f)(k)) dμ(k) = ∫_K H₀((A' g)(k), f(t k)) dμ(k)`,

where `t = w_{σ⁻¹} w_σ` is `weylRepresentative F (permutedShape B σ) σ⁻¹ *
weylRepresentative F B σ` and `f(t k)` is the slice of `f` at `t k` for the shape `B`.
`UnnormalizedAdjointStatement` is the conjunction for `F = ℝ` and `F = ℂ`.

Remarks on the form of the statement.

- The forms `H₀`, `H` are only prescribed on the algebraic tensor products of the
  `(𝔤, K)`-modules, so the slice conditions are what makes the two integrands depend only on
  the `h_i`. They are the conditions of `AdjointFor`. `t` lies in `K`, so `f(t k)` is a slice of
  `f` at a point of `K` as well.
- The cone `c < Re(s_i − s_j)` on `inv(σ)` is a cone of absolute convergence: for `s` in it,
  `−σs̄` satisfies the corresponding condition for `σ⁻¹`, since `(σj, σi)` runs over the
  inversions of `σ⁻¹` when `(i, j)` runs over those of `σ`, and
  `(−σs̄)_{σj} − (−σs̄)_{σi} = conj(s_i − s_j)`. The statement asks for the identity only on such
  a cone, whose constant may depend on all the data except `s`, `A`, `A'`, `f`, `g`.
- `w_σ` is the Tits lift `titsLift` of the coordinate permutation of `σ`, and `w_{σ⁻¹}` that of
  `σ⁻¹` for the shape `σB`; their product is a diagonal matrix of signs, constant on each block
  of `B`: the sign on the coordinates of block `i` is `(−1)^{e_i}` with `e_i` the sum of the
  `N_j` over the blocks `j` that `σ` inverts with `i`. It can be the identity, for instance
  when two blocks of size `2` are exchanged; the statement keeps the left translation by the
  full product in every case. Knapp's operators
  are attached to pairs of parabolic subgroups with the same Levi, and no Weyl representative
  enters his formula; with representatives, the change of variables relating the integral of
  `σ` to that of `σ⁻¹` produces the left translation by the product of the two
  representatives, here `t`. The p-adic statement of
  `Langlands.Representation.NormalizedIntertwining.AdjointInputs` has the same form.

## `UnitaryPairFactorConjugationFor` and `UnitaryPairFactorConjugationStatement`

`UnitaryPairFactorConjugationFor F S` concerns `a ∈ Fˣ` (the additive character `ψ_a` of `S`),
irreducible admissible blocks `b` of `GL_n(F)` and `b'` of `GL_t(F)` that are unitarizable
(`S.IsUnitarizable`: an invariant positive form skew under `𝔤𝔩`), complex numbers `c`, `c'`
by which `−1 ∈ K` acts on the `K`-finite vectors of `b` and `b'` (`gkRep (−1) v = c • v`), and
Langlands parameters `xs`, `ys` of `b` and `xs'`, `ys'` of `b'` (`S.IsParameter`). It asserts
for every `z ∈ ℂ`:

- `conj((S.pairL ys' (ys.map S.dual)).denominator (z̄)) = (S.pairL xs (xs'.map S.dual)).denominator z`,
  that is, `conj L(z̄, b' × b̃) = L(z, b × b̃')` for the reciprocal-entire `L`-factors;
- `conj(S.pairEpsilon ys' (ys.map S.dual) a z̄) = c^t c'^n S.pairEpsilon xs (xs'.map S.dual) a z`,
  that is, `conj ε(z̄, b' × b̃, ψ_a) = c^t c'^n ε(z, b × b̃', ψ_a)`.

`UnitaryPairFactorConjugationStatement` is the conjunction for `realParameterSystem` and
`complexParameterSystem`.

Two parameters of each block appear because `IsNormalizedPresentation` chooses the parameters
of the blocks existentially, independently for `N(σ, π, ·)` and for `N(σ⁻¹, σπ, ·)`. The
Langlands parameter of an irreducible block is determined up to equivalence, and for the
Library's lists of blocks this means up to the order of the entries; the pair factors are built
from the entries. For `GL_n(ℂ)` the lists are multisets of characters of `ℂˣ`, unique by Knapp
(1994), Theorem 4 (c), printed p. 405, and (4.5) with Theorem 5, printed p. 406. For `GL_n(ℝ)`
the bijection is Knapp (1994), Theorem 2, printed p. 403, whose association (3.5) refers to the
order (2.5) of printed p. 400; the positive weights in `IsRealLanglandsParameter` remove the
choice between conjugate characters of `ℂˣ` in an induced block, as its docstring explains.
The order `IsRealLanglandsOrdered` used in the Library compares the real parts of the
exponents of the determinant twists, not the rank-weighted quantities printed in (2.5); the
chamber computation in `Langlands/Representation/Archimedean/RealGenericParameterReduction.md`
explains this correction. The content of the
conjugation is the following. Let `φ`, `φ'` be the parameters of `b`, `b'`. Since `b` and `b'`
are unitarizable, their complex conjugates are their contragredients, so `φ̄ ≅ φ^∨` and
`φ̄' ≅ φ'^∨`. Hence the complex conjugate of `φ' ⊗ φ^∨` is `φ'^∨ ⊗ φ ≅ φ ⊗ φ'^∨`. The
`L`-factor of a conjugate parameter is the conjugate function, `conj L(z̄, V) = L(z, V̄)`, which
gives the first identity. For the second, conjugation also replaces `ψ_a` by
`ψ̄_a = ψ_{−a}`, and Tate (3.4.4)/(3.6.6) gives `ε(z, V, ψ_{−a}) = (det V)(−1) ε(z, V, ψ_a)`;
consistently, (3.6.7)–(3.6.9) give `conj ε_L(V, ψ) = ε_L(V*, ψ⁻¹)` for unitary `V`. For
`V = φ ⊗ φ'^∨`, `(det V)(−1) = (det φ)(−1)^t (det φ')(−1)^{−n}`. The archimedean
correspondence is compatible with central characters, so `(det φ)(−1)` is the scalar `c` by
which `−1` acts on `b`, and `(det φ')(−1) = c'`; since `c' = ±1` the sign is `c^t c'^n`.

## `AdjointReductionStatement`

`AdjointReductionStatement` is the implication
`UnnormalizedAdjointStatement → UnitaryPairFactorConjugationStatement → AdjointStatement`.
The intended argument, the archimedean form of MW's "immediate" proof, is as follows. Write
`r = n/d` with `n = normalizingNumerator` and `d = normalizingDenominator`, so that a normalized
presentation `P` and the unnormalized presentation `P₀` from its definition satisfy
`n(s) P₀.den(s) P.num(s) = P.den(s) d(s) P₀.num(s)`, and similarly `P'`, `P₀'` with `n'`, `d'`
for `N(σ⁻¹, σπ, ·)`. In the compact pictures `f` and `g` give fixed charts `φ` and `ψ`; the two
sides of the identity become `P.den(s)⁻¹ X(s)` and `conj(P'.den(−σs̄))⁻¹ Y(s)`, with
`X(t) = ∫_K H(ψ(k), P.chartNumerator t φ k)` and
`Y(t) = ∫_K H₀(P'.chartNumerator (−σt̄) ψ k, φ(k))`, both holomorphic in `t`. On the cone of
`UnnormalizedAdjointStatement` and of the two unnormalized presentations, the unnormalized
adjoint identity, the scalar `∏_{(i,j)} c_i^{N_j} c_j^{N_i}` (over `inv(σ)`) by which
`f ↦ f(t ·)` acts, and the conjugation of the factors (which gives
`conj n'(−σt̄) = n(t)` and `conj d'(−σt̄) = ∏_{(i,j)} c_i^{N_j} c_j^{N_i} d(t)`) show that the
entire function `conj(P'.den(−σt̄)) X(t) − P.den(t) Y(t)` vanishes on an open set, hence
everywhere. The two signs cancel because `t` is a sign on each block. At `t = s` this is the
identity of `AdjointFor`.
