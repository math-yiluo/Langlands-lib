# Induction on the perverse amplitude

`perverseWeightBounds` proves the two reductions in
`PerverseWeightBoundsStatement`. The proof follows the induction of
Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100
(1982), Theorem 5.4.1, printed p. 141, and gives the lower bound by a
second induction.

Write $P_w$ for either weight bound. The Weil realization commutes with
shifts. Applying the shift formula for upper Weil weights gives
$P_{w+i}(L[i])\iff P_w(L)$ for the upper bound. For the lower bound
we apply the same formula to the dual, whose shift is $-i$.
Monotonicity then shows that $[-1]$ preserves the upper bound at fixed
$w$, and $[1]$ preserves the lower bound.

For upper weights, `upperPieces` applies the assumed degree-zero
estimate to $L[i]$ when $L$ lies in perverse degrees at most $i$.
The shift comparison for truncations gives the bound on
${}^p\tau_{\ge i}L$. Starting from an upper bound on the perverse
degrees of $K$, `descendBound` takes $L={}^p\tau_{\le i}K$ and
rotates the truncation triangle backwards. Its outside terms are
$({}^p\tau_{\ge i}L)[-1]$ and $L$. Extension closure gives the bound
on ${}^p\tau_{\le i-1}K$. This proves the bound on all upper
truncations and hence on all graded factors.

For lower weights, `lowerPieces` and `ascendBound` start from a lower
perverse degree bound. With $L={}^p\tau_{\ge i}K$ the forward rotation
has outside terms $L$ and $({}^p\tau_{\le i}L)[1]$. This gives the
bound on ${}^p\tau_{\ge i+1}K$. The interchange isomorphism for
truncations identifies the graded factors in the two orders.

Finally `criterionOfPieces` uses `gradedPieceIso` and the shift formula
to identify the weight condition on each factor with the required one
on perverse cohomology. `of_graded_factors` gives the converse and
both truncation bounds by extension closure. Boundedness comes from
`middleAmplitude`, and `arithmeticExtensions` supplies the closure
properties. Each degree-zero estimate follows immediately from the
corresponding truncation bound in the criterion.
