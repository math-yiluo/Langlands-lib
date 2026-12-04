# Extending the common-Levi expansion to all unitary characters

`commonLeviSmoothExpansion_of_dense` extends a dense identity for the weighted weak constant term of a semistandard orbit section to a pointwise finite smooth expansion on the whole unitary torus.

## Setting

The ambient group `G` is connected reductive over a nonarchimedean local field `F`, and `i` is a maximal split torus. For each semistandard spectral index `p` the data fix a split component `a p` of the chosen Levi model with normal split centre, a Borel measurable structure and a Haar measure `mu p` on the quotient of the Levi of `p` by that split centre, and compact data `d p`. They also fix Weyl section comparison data `C` for these choices (it supplies the cocharacter presentations of the indices and the component coefficients of orbit sections), orbit packet data `Q t` at every element `t` of `Θ` for its presentation and its base discrete series, and a unit `τ` of `F` whose powers tend to `0`.

The theorem concerns an element `t = (p, O)` of `Θ`, a target index `q`, and a smooth coherent orbit section `Y` at `t`. For a unitary unramified character `χ` of the Levi of `p` and a point `x` of the Levi of `q`, the weighted weak term is the component density of `Q t` at the discrete-series class of the twist of the base of `O` by `χ`, times the opposite weak constant term with respect to the presentation of `q` and `τ`, at `x`, of the component coefficient of `Y` at that class.

## Statement

The hypotheses are a finite index set `W` and, for each `s` in `W`:

- an irreducible admissible representation `π s` of the Levi of `q`, square integrable modulo the split centre of `q` for `mu q`;
- a surjective continuous homomorphism `θ s` from the unitary unramified characters of the Levi of `p` to those of the Levi of `q`;
- a finite smooth family `B s` of coefficient tensors of `π s` on the circle torus of the chosen Levi model of `q` (a finite sum of fixed tensors, each multiplied by a scalar function on the finite product of circles that is infinitely differentiable after pullback to real-angle coordinates);

together with a dense set `D` of unitary characters of the Levi of `p` on which, for every `x`, the weighted weak term at `χ` and `x` equals the sum over `s` of `(θ s χ)(x)` times the coefficient at `x` of `B s` at the circle coordinates of `θ s χ`.

The conclusion gives finitely many surjective continuous homomorphisms `θ' k` between the same unitary character groups, scalar functions `φ k` on the unitary characters of the Levi of `q` whose composite with the inverse circle coordinates is smooth on the finite product of circles (infinitely differentiable after pullback to real-angle coordinates), irreducible admissible representations `π' k` of the Levi of `q`, square integrable modulo its split centre for `mu q`, and fixed coefficient tensors `c k` of `π' k`, such that for every unitary character `χ` and every `x`, the weighted weak term equals the sum over `k` of `φ k (θ' k χ)` times `(θ' k χ)(x)` times the coefficient of `c k` at `x`.

## Proof

The weighted weak term is continuous in `χ`: the discrete-series orbit map is continuous, the component density is continuous on the orbit, and the opposite weak constant term of the component coefficient is continuous in the orbit parameter. `exists_smoothCoefficientExpansion_of_dense` then extends the dense identity across the torus and writes it with fixed tensors and smooth scalar functions; each new term inherits the transport and the representation of one original branch.

This is the passage from V.1.1 and Corollary V.2.3 to the finite smooth expansion on p. 304 of Waldspurger. [La formule de Plancherel pour les groupes p-adiques](https://doi.org/10.1017/S1474748003000082)
