# The spherical Hecke algebra of a Kazhdan–Patterson cover and its transfer from `GL_r`

`KPSphericalHeckeTransferStatement` states Theorems 3.3 and 3.4 of Kazhdan and Patterson,
*Towards a generalized Shimura correspondence* (Adv. Math. 60 (1986)), §3 "Spherical
functions": for a nonarchimedean local field `F` of characteristic zero, on the
Kazhdan–Patterson cover `G̃` of `GL_r(F)` with `|n|_F = 1`, the genuine
spherical functions with a fixed central character form a commutative algebra spanned by
explicit double coset functions, and the map `t_!`, which sends the double coset function of
`h` to that of `t(h) = s(hⁿ)`, is an isomorphism from the spherical Hecke algebra of
`GL_r(F)` onto it.

This file states the theorems and does not prove them. It also contains the three
definitions the statement uses, and the half modulus `kpDiagonalHalfModulus`.

## Spherical functions without measures

The definitions are made for a group `G`, a subgroup `K` and a homomorphism `ζ : C → G`,
with a character `χ : C → ℂˣ`. In the statement `ζ(C)` is the centre: the scalar matrices
`GeneralLinear.scalar` for `GL_r(F)`, and the inclusion of `Subgroup.center` for `G̃`.

- `IsSphericalHeckeFunction K ζ χ φ`: `φ(k₁ g k₂) = φ(g)` for `k₁, k₂ ∈ K`,
  `φ(ζ(c) g) = χ(c)⁻¹ φ(g)`, and `φ` vanishes outside finitely many double cosets
  `K s ζ(C) K`. Kazhdan and Patterson require compact support modulo the centre; for a
  compact open `K` and a central `ζ(C)` this is the same condition, since a compact set is
  covered by finitely many open double cosets `K s K`.
- `sphericalConvolution K ζ φ ψ g = ∑ᶠ φ(x) ψ(x⁻¹ g)`, summed over one representative `x`
  (`Quotient.out`) of each left coset of `K ⊔ ζ(C)`; a `finsum` is `0` when infinitely many
  summands are non-zero. Kazhdan and Patterson convolve over `G/Z` for the Haar measure with
  `meas(KZ/Z) = 1` (p. 191). On an abstract group the finite double-coset support of
  `IsSphericalHeckeFunction` does not make the sum finite: in `ℤ² ⋊ C₂`, with the involution
  `w` swapping the axes and `K = ℤ × {0}`, the double coset `KwK` contains infinitely many
  left cosets `xK`. The identification with the integral uses the hypotheses of the
  statement, which hold for both groups of §3: `G` is locally compact and Hausdorff, `K` is
  compact and open, and `ζ(C)` is central with closed image. Then the image of each double
  coset `K s ζ(C) K` in `G/ζ(C)` is compact and covered by finitely many open sets
  `x K ζ(C)/ζ(C)`, so finitely many summands are non-zero. For spherical `φ` and `ψ` with
  the same central character the integrand `x ↦ φ(x) ψ(x⁻¹ g)` is invariant under right
  multiplication by `K` (bi-invariance) and by `ζ(C)` (the factors `χ(c)⁻¹` and `χ(c)`
  cancel), so the summand does not depend on the representative, and each left coset
  `x K ζ(C)/ζ(C)` has measure one, so the integral is this sum. Outside spherical functions
  the sum is used nowhere in the statement.
- `IsSphericalCosetFunction K ζ χ x a φ`: `φ(k₁ x ζ(c) k₂) = a χ(c)⁻¹` and `φ = 0` off
  `K x ζ(C) K`. Such a `φ` exists exactly when these prescribed values are consistent, and it
  is then unique.

`kpDiagonalHalfModulus F a = ∏_{i<j} |aᵢ / aⱼ|_F^{1/2}` is the function
`μ(h) = |h^ρ|` of Kazhdan–Patterson 1984, §I.1 (p. 58), at `h = diag(a)`, with `|·|_F` the
normalized absolute value `LocalField.residueNormalizedAbsoluteValue`. It is the half
modulus `δ_B^{1/2}` of the upper triangular Borel subgroup. On the cover Kazhdan and
Patterson evaluate `μ` through the projection, so at `t(a) = s(diag(a)ⁿ)` it is
`kpDiagonalHalfModulus F (a ^ n)`.

## The data

- `F` a nonarchimedean local field of characteristic zero (`[CharZero F]`; the standing
  assumption of the paper, stated at its opening on p. 163) with a primitive `n`-th root of
  unity and `|n|_F = 1` (the additional assumption of §3, p. 191), so the residue
  characteristic does not divide `n`. Local fields of positive characteristic are excluded,
  as in the source.
- `H` the Hilbert symbol `KTheory.hilbertNormResiduePairing hζ` or its inverse, `c ∈ ℤ`,
  and the factor set `G = steinbergKPCocycle … H 0 · determinantTwist H c` of the
  Kazhdan–Patterson cover of `GL_r(F)`, as in the other statements of this directory.
- `D` local splitting data with `IsKPNormalizedIntegralSplitData G D hn`: its base is
  `K = GL_r(𝒪)` and its lift is the normalized integral splitting of Kazhdan–Patterson
  1984, §0.1. Its range `D.lift.range` is the group `K*` of the source ("the canonical lift
  of `K`").
- `ε` a faithful character of `μ_n(F)`, and `χ̃` a character of the centre `Z̃` of `G̃`
  with `χ̃(inl a) = ε(a)` and `χ̃ = 1` on `Z̃ ∩ K*`, as in the source.
- `χ : Fˣ → ℂˣ` with `χ(z) = χ̃(s(zⁿ))`, where `s(zⁿ)` is `scalarPowerLift G n z`, the
  section of the factor set at `zⁿ · 1_r`. This is the source's `χ = χ̃ ∘ t` on the centre
  `Z°` of `GL_r(F)`.
- `t(a) = sectionMap G (diagonalUnits (a ^ n))`, the source's homomorphism
  `t : H → H̃, h ↦ s(hⁿ)` on the diagonal torus.

## The assertion

The statement is the conjunction of:

1. For every `a : Fin r → Fˣ` there is a function with `IsSphericalCosetFunction` on
   `GL_r(F)` at `diag(a)` with value `μ(diag(a))`, and one on `G̃` at `t(a)` with value
   `μ(t(a))`. This is Theorem 3.3 (i), that the functions `φ̃_h` are well defined, for
   `h ∈ t(H)`, and the same for `GL_r(F)` (the case `n = 1`, which the source uses for
   `H_χ`).
2. Every genuine spherical function on `G̃` lies in the span of the functions in 1
   (Theorem 3.3 (i)).
3. Convolution of genuine spherical functions on `G̃` is commutative (Theorem 3.3 (ii)).
4. There is a linear map `T` from functions on `GL_r(F)` to functions on `G̃` sending the
   double coset function of 1 at `diag(a)` to the one at `t(a)` for every dominant `a`
   (`|a₁|_F ≤ ⋯ ≤ |a_r|_F`), which maps the spherical functions of `GL_r(F)` with central
   character `χ` bijectively onto the genuine spherical functions of `G̃` with central
   character `χ̃` and preserves convolution (Theorem 3.4: `t_!` is an isomorphism of
   algebras).

The restriction to dominant `a`, the Cartan representatives `diag(ϖ^{f₁}, …, ϖ^{f_r})` with
`f₁ ≥ ⋯ ≥ f_r` that Kazhdan and Patterson use in the proof of their Proposition 3.2, is
needed for `t_!` to be well defined. For a permutation `w`, `diag(a)` and its conjugate
`diag(a^w)` lie in the same double coset, so their double coset functions differ by the factor
`μ(diag(a^w)) / μ(diag(a))`, while those at `t(a)` and `t(a^w)` differ by its `n`-th power.
A linear map sending both functions on `GL_r(F)` to their counterparts would force these
factors to agree, which fails for `n > 1` whenever `μ(diag(a^w)) ≠ μ(diag(a))`.

Theorem 3.3 (i) takes `h` in `H̃_n Z̃`, the inverse image of the `n`-th powers of diagonal
matrices times the centre. Each such `h` is `ζ t(a) z` with `ζ ∈ μ_n(F)` and `z ∈ Z̃`, and
`φ̃_h` is then a non-zero multiple of `φ̃_{t(a)}`; so the span in 2 is the source's. The
values of `T` off the spherical functions are not constrained.

## What the statement does not include

Theorem 3.5 (spherical irreducible representations are subquotients of principal series)
and Proposition 3.6 (compatibility of `t_!` with the Satake transforms) are not stated.
Nor are the orbital integral identities `HI(φ, T, ξ)` of §5.

## Sources and provenance

- Kazhdan, Patterson, *Towards a generalized Shimura correspondence*, Adv. Math. 60 (1986),
  opening of the paper, printed p. 163: `F` is a local field of characteristic zero
  throughout.
- The same paper, §3, printed pp. 191–195: the assumption `|n|_F = 1`, the Haar measure
  normalization, the
  algebras `H̃_χ̃` and `H_χ`, Theorem 3.3 and Theorem 3.4 (printed p. 194, checked on the
  page image).
- Kazhdan, Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §I.1, printed p. 58:
  `μ(h) = |h^ρ|` with `ρ` half the sum of the positive roots; §0.1 for the normalized
  integral splitting.
