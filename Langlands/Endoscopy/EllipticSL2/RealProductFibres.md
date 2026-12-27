# Cancellation over repeated lifts of a central tuple

In the product setting of `RealProductCriterion`, let $z_j$ be distinct central tuples. Allow a finite set of terms $k$, with a map $\pi$ assigning each term to its projected tuple $z_{\pi(k)}$. Each term has coefficient $c_k$ and its own pair of lifts $b_k$ over this tuple. Let $w_k$ be the product of the local root lift signs, and $M_k$ the product comparison character `character` at $b_k$. Write

$$v_j=\sum_{\pi(k)=j} c_k w_k,\qquad v'_j=\sum_{\pi(k)=j} c_k M_k w_k.$$

`collect` forms the sums over fibres. `distribution_collect` groups equal evaluation arguments by the finite sum identity `Finset.sum_fiberwise`. No surjectivity of $\pi$ is needed.

## Interpolation and cancellation

Use non-norm orbit parameters, ambient Haar measures and compatible regular orbital measures, with lifts of the sampled regular tuples in $S$. For the auxiliary comparison assume smooth auxiliary characters, `IsChi` and the root parameter identities in `RealProductComparison`.

`genuine_fibres_iff` says that the Jordan coefficients must be `weights` of $v$ for the ordinary real factors and chosen Jordan quotient measures. The other condition is $z_j\in\overline S$ whenever $v_j\ne0$. These conditions suffice as well. Apply `lifted_iff` and `root_eq`, group the projected evaluations and use `orbital_iff`. For `auxiliary_fibres_iff`, first transport by `comparison_iff`, which replaces $v$ by $v'$ in both conditions.

Assume also Haar measures on the tori and genuine interpolation. Then `cancellation_iff` states that auxiliary interpolation with the same coefficients on both sides holds precisely when

$$\forall j,\qquad \sum_{\pi(k)=j}c_k w_k(M_k-1)=0.$$

Indeed the ordinary local factors are nonzero by `real_factor_ne_zero`. The all-positive pattern recovers each coefficient by `weights_injective`, so the two interpolations force $v'=v$. Conversely this equality preserves both the Jordan coefficients and the support condition. Subtraction within each fibre gives the displayed test. Hence cancellation can occur among different lifts over a single projected tuple.
