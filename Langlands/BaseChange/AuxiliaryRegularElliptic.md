# Regular elliptic elements with a generating residue

This module proves the regular ellipticity of the elements in the supports of
the auxiliary tests of this construction, which follows Henniart–Herb,
*Automorphic induction for GL(n)*, Appendix A.1–A.2 (printed pp. 185–186):
these elements are nonzero scalar multiples of integral matrices whose
residues have an irreducible characteristic polynomial. In this construction
the residues are chosen of maximal multiplicative order, which gives that
irreducibility (`irreducible_charpoly_of_orderOf`).

## Statements

* `charpoly_smul hz A`: for `z ≠ 0`,
  `charpoly(z A) = z^N · charpoly(A)(z⁻¹ X)`.
* `irreducible_charpoly_smul`: irreducibility of the characteristic
  polynomial is preserved by nonzero scalars.
* `irreducible_charpoly_of_orderOf`: over a finite field with `q` elements,
  a matrix `A ∈ M_n(k)`, `N = card n > 0`, of multiplicative order
  `q^N - 1` has an irreducible characteristic polynomial.
* `irreducible_charpoly_of_residue`: for a nonarchimedean local field `K`
  and `h ∈ M_n(O)`, if the residue of `h` has an irreducible characteristic
  polynomial, then so has `h` over `K`.
* `isRegularElliptic_of_residue`: if `K` has characteristic zero, `g ∈ GL_N(K)`
  equals `z h` with `z ≠ 0` and `h ∈ M_N(O)` whose residue has an irreducible
  characteristic polynomial, then `g` is regular elliptic
  (`JacquetLanglands.IsRegularElliptic`: separable irreducible
  characteristic polynomial).

## Proof

1. *Scaling.* The characteristic matrix of `z A` is `z` times the image of
   the characteristic matrix of `A` under `p ↦ p(z⁻¹ X)`; take determinants
   (`Matrix.det_smul`, `RingHom.map_det`). Substitution `X ↦ z⁻¹ X` is an
   automorphism of `K[X]` (`Polynomial.algEquivCMulXAddC`), and `z^N` is a
   unit, so irreducibility is preserved.
2. *Finite fields.* By `finrank_adjoin_eq_and_eq_pow`, `k[A]` has dimension
   `N` and its nonzero elements are powers of `A`, hence units. If
   `charpoly(A) = f g`, then `f(A) g(A) = 0` (Cayley–Hamilton), so `f(A) = 0`
   or `g(A) = 0`. A nonzero polynomial `p` with `p(A) = 0` has degree at least
   `N`, because `k[A]` is then spanned by `A^i`, `i < deg p`. So one factor
   has degree `0`, a nonzero constant.
3. *Lifting.* The characteristic polynomial of `h` is monic over `O`, with
   irreducible reduction, hence irreducible over `O`
   (`Polynomial.Monic.irreducible_of_irreducible_map`) and over `K`
   (Gauss's lemma, `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map`).
4. In characteristic zero an irreducible polynomial is separable.
