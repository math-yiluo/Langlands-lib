# Separation of common-Levi Weyl conjugates at a regular twist

On the regular part of an inducing orbit, two Weyl translates of the inducing representation are equivalent only if the lifts represent the same Weyl branch. This is the common-Levi case of the inequivalence used in Waldspurger V.1.1, pp. 289–290.

## A general normalizer statement

`normalizerConjugate_left_difference_mem_of_regular` concerns a topological group `H`, a subgroup `M`, and a smooth complex representation `A` of `M` that is normalizer regular: for every element `w` of the normalizer of `M`, the conjugate of `A` by `w` is equivalent to `A` only if `w` lies in `M`. For two normalizer elements `g` and `g'`, an equivalence between the conjugates of `A` by `g` and by `g'` forces `g' g⁻¹` to lie in `M`. The proof precomposes the equivalence with the inverse conjugation by `g'`, which yields an equivalence between the conjugate of `A` by `g'⁻¹ g` and `A`; regularity places `g'⁻¹ g` in `M`, and `M` is normal in its normalizer.

## Compact lifts with a common Levi

`commonLevi_conjugates_inequivalent` works over a nonarchimedean local field `F` with semistandard spectral indices `p` and `q` for a homomorphism `i` from a commutative group scheme to `G`, both of whose Levis contain the centralizer of `i`, and whose literal Levis are equal. It takes compact data `d` at `p`, a smooth complex representation `A` of the Levi of `p` that is normalizer regular, and two compact lifts `n` and `n'` into the compact subgroup of `d` of relative Weyl transporters from `p` to `q`, whose classes in the left quotient by the relative Weyl group of the Levi of `q` are different. It states that the pullbacks of `A` along conjugation by `n` and by `n'` (representations of the Levi of `q`) are not equivalent.

The proof reads each lift as an element of the normalizer of the Levi of `p`, using the equality of the two Levis, and identifies the two pullbacks with the normalizer conjugates of `A`. An equivalence would place `n' n⁻¹` in the Levi of `q` by the general statement, and the compact-lift description of the Weyl quotient then identifies the two classes.
