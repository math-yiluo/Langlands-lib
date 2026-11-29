# Integrating a majorant on one Cartan saturation

`Langlands.HarmonicAnalysis.UnitConjugation.integrableOn_of_cartanWeyl`
is a measure-theoretic consequence of Weyl integration. The orbit map has
domain a product of an orbital quotient and a Cartan parameter space. The
ambient weight pulls back to a weight on the Cartan, and the Weyl measure
has density \(d^2\). The set \(S\) cuts off the ambient integral on the
saturation \(U\). The hypotheses bound the orbital integral of this cutoff
after multiplication by \(d\), confine the contributing parameters to \(K\),
and bound the integral of the Cartan weight after multiplication by \(d\)
over \(K\).

The proof applies the Weyl identity to the weight multiplied by the indicator
of \(S\). Tonelli gives a Cartan integral whose factors are the normalized
weight and the normalized orbital integral of the indicator. Their product
is bounded by the indicator of \(K\) times the normalized weight times the
uniform orbital bound. Division by the nonzero Weyl scalar gives finiteness
of the original nonnegative integral and hence Bochner integrability of
the real-valued weight on \(S\cap U\).

The argument isolates the Weyl-integration step in Harish-Chandra,
*Harmonic Analysis on Reductive \(p\)-adic Groups* (1970), Part VIII §3,
printed pp. 101–103. In the Lie algebra setting the Weyl formula appears in
Harish-Chandra, *Admissible Invariant Distributions on Reductive \(p\)-adic
Groups* (1999), §1.3, Lemma 1.8.
