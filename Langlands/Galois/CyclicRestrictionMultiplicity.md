# Galois representations isotypic on a cyclic extension

Module `Langlands.Galois.CyclicRestrictionMultiplicity`, namespace
`Langlands.GaloisRepresentation.CyclicRestriction`. This is the Galois-theoretic step of
Henniart (2001, §5.10), where the `ℓ`-adic representation is semisimple. Let `A` be a
semisimple continuous representation of `Gal(K̄/K)`, and `B` one whose restriction to
`Gal(D̄/D)` is irreducible with scalar endomorphisms. Suppose that at almost every finite place
of `D` the Euler polynomial of the restriction of `A` is the `a`-th power of that of the
restriction of `B`. Let `H` be the image of `Gal(D̄/D)`, and suppose that `σ ^ p ∈ H` with
`p ≠ 0`, that every element is `σ ^ m * h` with `h ∈ H`, and that `χ` is a character trivial
on `H` with `χ σ` a primitive `p`-th root of unity. Then the main theorem gives exponents
`j i < p` such that every characteristic polynomial of `A` is the product of those of the `a`
twists `χ ^ j i ⊗ B`. The module states this identity of characteristic polynomials and
derives Euler polynomials from it. It does not state an equivalence of representations. Without
semisimplicity of `A` such an equivalence can fail. For example, take `K = ℚ`, `D = ℚ(ζ₃)`, `B`
trivial of rank one, and for `A` the unipotent representation of rank two with upper-right entry
`log(ε₃(g) ^ 2)`, where `ε₃` is the `3`-adic cyclotomic character. It is unramified at the
finite places of `D` not above `3`, with Euler polynomial `(1 - X) ^ 2` there, so the hypothesis
on Euler polynomials holds with `a = 2`. Its restriction to `Gal(D̄/D)` is nontrivial, whereas
every sum of twists of `B` by characters trivial on `Gal(D̄/D)` is trivial there.

## Linear algebra

- `diagonalEnd k W a` sends an endomorphism of `W` to its diagonal action on `Fin a → W`, as a
  linear map of endomorphism spaces. `diagonalPower_eq_diagonalEnd` relates it to the
  `diagonalPower` of `Langlands.Weil.Representation.CyclicIsotypicTwist`.
- `isSemisimple_diagonalPower`: `a` copies of a semisimple representation are semisimple. The
  sum of the images of the `a` coordinate inclusions is everything.
- `charpoly_smul_reverse`: `(c • f).charpoly.reverse = f.charpoly.reverse.comp (C c * X)`,
  computed with `Matrix.reverse_charpoly` in a basis.
- `reverse_prod`: reversal of polynomials over a field is multiplicative on finite products
  (`reverse_mul_of_domain`).

## `a` copies of a Galois representation

For a continuous representation `B` of `Gal(K̄/K)` with coefficients in a topological field
`C`:

- `diagonalObject B a` is the continuous representation on `Fin a → B`. Continuity comes from
  continuity of the linear map `diagonalEnd` for the module topologies.
- `characteristicPolynomial_diagonalObject` and `eulerPolynomial_diagonalObject`: its
  characteristic and Euler polynomials are the `a`-th powers of those of `B` (`charpoly_pi`,
  `reverse_prod`).
- `isSemisimple_diagonalObject`: semisimplicity is inherited from `B`.
- `HasEulerPolynomialAt.diagonalObject`: if `B` has Euler polynomial `P` at `v`, then
  `diagonalObject B a` has Euler polynomial `P ^ a` at `v`.

## Twists

`hasEulerPolynomialAt_of_charpoly_twist`: suppose every characteristic polynomial of `A` is
`∏ i, (χ g ^ j i • B g).charpoly` for a character `χ : Gal(K̄/K) →* Cˣ` and exponents
`j : Fin a → ℕ`. Suppose also that, at a finite place `v`, `A` is unramified, `B` has Euler
polynomial `P`, and `χ` takes the value `c` at every geometric Frobenius lift at `v`. Then `A`
has Euler polynomial `∏ i, P.comp (C (c ^ j i) * X)` at `v`. The proof evaluates the identity at
a geometric Frobenius lift for which `B` has Euler polynomial `P`, and applies `reverse_prod` and
`charpoly_smul_reverse`.

## The main theorem

`exists_charpoly_twist_of_eulerPolynomial_pow`. Let `D/K` be normal with `D` a number field,
`ι : K̄ → D̄` a `K`-embedding of algebraic closures, and `C` an algebraically closed Hausdorff
topological field of characteristic zero. Let `A` and `B` be continuous representations of
`Gal(K̄/K)` over `C`, and write `H` for the image of `Gal(D̄/D)` under restriction along `ι`.
Assume:

- `A` is semisimple;
- the restriction of `B` along `ι` is irreducible with scalar endomorphisms;
- at almost every finite place `w` of `D` there is `Q` such that the restriction of `A` has Euler
  polynomial `Q ^ a` and the restriction of `B` has Euler polynomial `Q`;
- `σ ^ p ∈ H` with `p ≠ 0`, and every element of `Gal(K̄/K)` is `σ ^ m * h` with `h ∈ H`;
- `χ : Gal(K̄/K) →* Cˣ` is trivial on `H`, and `χ σ` is a primitive `p`-th root of unity.

Then there are `j : Fin a → ℕ` with `j i < p` and
`characteristicPolynomial A g = ∏ i, (χ g ^ j i • B g).charpoly` for all `g`.

Proof. `H` is normal (`range_restrictionAlongClosure_normal`). The restriction of `A` to the
image is semisimple by `finiteDimensionalNormalRestrictionSemisimplicity`, and `a` copies of the
irreducible restriction of `B` are semisimple. `QuadraticFrobeniusPatching.equiv_of_eventually_hasEulerPolynomialAt`
(Chebotarev density and Brauer–Nesbitt) gives an equivalence between the restriction of `A` and
`diagonalObject` of the restriction of `B`. Its underlying linear equivalence intertwines the
actions of `H`. Scalar endomorphisms over `D` give the scalar hypothesis of
`exists_charpoly_character_twist` of `Langlands.Weil.Representation.CyclicIsotypicTwist`, which
concludes.
