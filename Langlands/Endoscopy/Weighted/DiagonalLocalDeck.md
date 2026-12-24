# Local deck maps at the marked fibres of a diagonal twist

For a diagonal twist \(T\) over the local field \(D\), write \(\Omega\)
for its separable closure and \(s\) for either chart index. Composing the
expansion at the marked branch with the unramified series coordinates
gives an injection \(j_s\) of the chart ring into \(\Omega\) (`localChart`).
There is a homomorphism
\[
  \lambda_s:\operatorname{Gal}(\Omega/D)\longrightarrow\mu_n(K)
\]
such that \(\tau j_s(x)=j_s(\lambda_s(\tau)x)\), where a root of unity
acts on \(x\) by the chart deck action. This is `localDeck_spec`.

To construct \(\lambda_s\), first use `arithmetic_series` and the Frobenius
rule of `UnramifiedSeries` to identify the distinguished Frobenius action
with the multiplier \(\xi_s\) of the marked branch. For a given \(\tau\),
choose the exponent \(m\) from the `powers` property, which represents the
action of \(\tau\) on all the embedded series and its given finite projection.
Then \(\xi_s^m\) has the required action by induction on \(m\). Freeness
of the deck action on ring maps (`rationalDeck_free`) gives uniqueness
and proves the identity and product laws by comparing the actions.

At the split fibre the multiplier is one, so `localDeck_split` gives the
trivial homomorphism. At the twisted fibre the map \(d\) of `DiagonalTwist`
sends the multiplier to the prescribed quotient's Frobenius element.
Thus \(d(\xi_s^m)\) is the prescribed image of \(\tau\) by the same choice
of \(m\). The two conclusions are combined in `comp_localDeck`.
