# Irreducible heads in the two weight orders

The standard modules in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §3.3, pp. 68–69, use two kinds of ordering.
Within each Levi block all summands of one weight have already been
combined, so the remaining real exponents decrease strictly. In the
standard module for the full group the same weight can occur in several
Levi blocks. The ordered list can thus have ties.

`TemperedStandardHeadStatement` collects the two corresponding consequences
of the Langlands classification for a p-adic field with topological data
\(T\). Let \(D\) be a block shape of positive total rank, let each
\(\pi_i\) be irreducible tempered, and let \(v\) be a weakly decreasing
list of real exponents. The source \(X\) is `T.twistedProductInduced D π v`,
the normalized induction of the \(\pi_i|\det|^{v_i}\) in this order.
The target \(Y\) is the same product in reverse order, reversing both
the representations and the exponents.

1. \(X\) has an irreducible head. In `Classification.HasIrreducibleHead`,
   there exists an irreducible quotient and all irreducible quotient maps
   have the same kernel, in the specified carrier universe.
2. If the exponents decrease strictly, every nonzero intertwining map
   \(A:X\to Y\) realizes this head on its image. The conclusion uses
   `Classification.IsIrreducibleHead` for the actual range representation.

The first assertion is motivated by refining tempered factors into
unitary square-integrable factors and grouping equal exponents, as in
`NormalizedIntertwining.QuotientImage.exists_upper_opposite`. The second
uses the opposite induction for a regular tempered Langlands datum, as
in `Langlands.TemperedOppositeImage.isIrreducible_image`. The
assertions are formulated independently of any analytic normalization
of \(A\). In particular the second applies to a nonzero reversal value
in the real twisted product model.
