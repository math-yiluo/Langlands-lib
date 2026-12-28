# Products of place ratios along a tower

Let \(i\le j\) have Galois groups \(Q_i,Q_j\) and let \(p:Q_j\to Q_i\)
be the quotient map. Fix the same lifts of places at both levels. For a
function \(f\) on the places at level \(j\) with values in \(\bar F^\times\),
`Index.fiberProd` gives the function
\[
  (Pf)(qv_i)=\prod_{p(s)=q} f(sv_j),\qquad v\in S_i.
\]
Here \(v_i,v_j\) denote the chosen places above \(v\). Only the base
places in the smaller set occur. `Index.placeOver` implements \(sv_j\).

This is the multiplicative dual of the divisor map \(p_{K/E}\) in
Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.1, in the discussion of the variation
of Tate's classes with the extension. Indeed the kernel of \(p\) acts
transitively on the places above \(qv_i\), and the product counts each
one with multiplicity the order of its stabilizer in that kernel.

`fiberProd_eq` proves independence of the representative \(q\). The two
representatives differ by right multiplication by a decomposition group
element. Lift it through the local quotient map, then multiply on the
right by this lift to match the two fibres. The factors agree because
the lift fixes \(v_j\).

`PlaceRatios` encodes a function modulo constants by its pairwise ratios.
If \(f\) and \(g\) have the same ratios, their pointwise quotient is
constant. The quotient \(Pf/Pg\) is that constant raised to the common
cardinality of the fibres. The proof of `ratios_fiberProd_congr` chooses
a point over one of the two places being compared, so this argument needs
no nonemptiness assumption on \(S_i\). Consequently the product descends
to the homomorphism `Index.pushRatios`. Its evaluation on the ratios of
any given function is `pushRatios_ofFunction`.
