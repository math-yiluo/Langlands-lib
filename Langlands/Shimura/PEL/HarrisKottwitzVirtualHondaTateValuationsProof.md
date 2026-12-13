# Proof of the finite valuation bounds

`KottwitzPointCount.virtualReferenceValuations` proves
`VirtualReferenceValuationsStatement`. The proof expands the geometric
conjugacy argument of Kottwitz, *Points on some Shimura varieties over
finite fields*, proof of Lemma 18.1, printed p. 438.

Take the ordered norm \(N\) and the monic annihilator \(q\) supplied by
`virtualLatticeNorm`. Norm matching gives a unit conjugating the image of
\(N\) over \(F=\overline{\mathbf Q}_p\) to \(1\otimes\iota(g)\). For each
embedding \(\phi:M\to F\), choose a rational linear left inverse to
\(\iota:M\to A\), compose it with \(\phi\), and extend scalars to give an
\(F\)-linear functional on \(F\otimes_{\mathbf Q} A\). It takes the
conjugated image of \(N^i\) to \(\phi(g)^i\). Checking sums of monomials
therefore transports the vanishing equation to \(\phi(g)\). The coefficients
land in the valuation ring by definition of `virtualIntegers`. Integral
closedness places \(\phi(g)\) in that ring too.

For a prime \(v\) over \(p\), `exists_embedding_of_natCast_mem` supplies a
\(\phi\) inducing it. Write \(gd=a\) or \(ga=d\) with \(a,d\) integral
and \(d\) outside the prime. The first case gives the bound directly. In
the second case membership of \(a\) in the prime would put \(d\) there by
the bound on \(\phi(g)\), so \(a\) and \(d\) are both local units.

Finally every natural number prime to \(p\) is a unit of the valuation
ring at \(v\) by coprimality. The localization map therefore takes the
prime-local unit in `virtualMultiplier` to a unit there. Only the power
of \(p\) contributes to the valuation.
