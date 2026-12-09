# Iterated evaluation laws for sums of functions of finitely many coordinates

This module generalizes the iteration of `MultilinearFiniteEvaluation` from multilinear functionals to arbitrary functions of the coordinates. The data are a finite family of measure spaces `(X i, μ i)` with σ-finite measures, data types `A i`, value types `P i` (no linear structure is used), a "source" map `src i : A i → X i → P i` and a "value" map `val i : A i → P i` at each coordinate. They also include finitely many functions `Φ j : (∀ i, P i) → ℂ` and data `a j : ∀ i, A i`, for `j : Fin d`.

## Definitions

- `HasUpdateEvaluation μ src val Φ a i` is the evaluation law at the coordinate `i`. For every choice `c j : ∀ k, P k` of the other coordinates, let the integrand be `x ↦ ∑ j, Φ j (c j with coordinate i replaced by src i (a j i) x)`. If it is integrable for `μ i`, its integral is `∑ j, Φ j (c j with coordinate i replaced by val i (a j i))`. The law is asked for the given `Φ` and `a` only, not for all linear functionals as in `HasFiniteEvaluation`.

The families `mixed src S a c` and `evaluated val S a c` of `MultilinearFiniteEvaluation` are used unchanged. Their coordinates in `S` are `src i (a i) (x i)` (respectively `val i (a i)`), and they agree with `c` off `S`.

## Results

- `integral_sum_mixed_of_update`: assume the evaluation law at every coordinate of a finite set `S`. If `x ↦ ∑ j, Φ j (mixed src S (a j) (c j) x)` is integrable for the product measure on the coordinates of `S`, its integral is `∑ j, Φ j (evaluated val S (a j) (c j))`.
- `integral_sum_pi_of_update`: the case where every coordinate of a finite index type is integrated. If `x ↦ ∑ j, Φ j (fun i => src i (a j i) (x i))` is integrable for `Measure.pi μ` and the law holds at every coordinate, the integral is `∑ j, Φ j (fun i => val i (a j i))`.

Only the integrability of the summed integrand over all coordinates is assumed. The proof is the induction of `integral_sum_multilinear` over `S`. A set `{b} ∪ S` is split as `X b × ∏_{i ∈ S} X i` by `MeasurableEquiv.piFinsetUnion`. Fubini's theorem (`Integrable.prod_right_ae`) makes the inner integrand over `S` integrable for almost every `x_b`, so the induction hypothesis evaluates it. The function of `x_b` it produces is almost everywhere equal to the inner integral, which is integrable by `Integrable.integral_prod_left`. The law at `b` then applies with the coordinates of `S` already evaluated (`evaluated_update`, `evaluated_union`). The case of all coordinates transports `Measure.pi μ` to the product over `Finset.univ` by `measurePreserving_piCongrLeft`.

## Mathematical origin

This is the elementary iteration of Fubini's theorem behind factorizations of integrals over finitely many places into local integrals. An example is the factorization of a global intertwining integral into local intertwining operators at finitely many places: C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), at the opening of §III.1, pp. 649–650, write the normalized global operator on sections spherical outside a finite set of places as a finite product of normalized local operators. The lemma itself is elementary measure theory and is not taken from that article. Only integrability over all coordinates is assumed, and the integrability of the partial integrals is derived from it.
