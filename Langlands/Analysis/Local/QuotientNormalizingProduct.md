# A product measure comparison with a quotient normalizing function

Let \(j:H\to G\) be a continuous homomorphism of topological groups,
with \(H\) locally compact, Hausdorff and second countable. Let \(S\le G\)
and \(T\le H\), with \(T\) closed. The groups, subgroups and left quotient
\(T\backslash H\) carry their Borel measurable structures. Assume \(\mu_G\)
is s-finite, meaning a countable sum of finite measures, and is left invariant
and inversion invariant. Assume \(\mu_H\)
and the right-invariant measure \(\mu_T\) are finite on compact sets.
Let \(\nu\) on \(T\backslash H\) be compatible with \(\mu_H\) and \(\mu_T\).

Suppose the pushforward of \(\mu_S\) under inclusion into \(G\) equals
the pushforward of \(\mu_T\) under \(j|_T\), and \(\rho\) is a normalizing
function for \(\mu_S\) on \(G\). Then `map_normalizing_prod_leftQuotient`
sends the product \((\rho\,d\mu_G)\times d\mu_H\) along
\((g,h)\mapsto(g^{-1}j(h),Th)\) to \(d\mu_G\times d\nu\).

To prove equality of the measures, the proof integrates measurable
nonnegative functions and changes variables in the ambient coordinate
from \(g\) to \(k=g^{-1}j(h)\). The remaining density in the \(H\)
coordinate is \(\rho(j(h)k^{-1})\). The Weil formula for \(T\backslash H\)
averages this density over the \(T\)-fiber. After transporting the
subgroup measure into \(G\), that average is one by normalization.
Tonelli's theorem interchanges the ambient and slice integrations.

The proof uses `IsCompatible.lintegral_eq_lintegral_quotientAverageENNReal`
and `IsNormalizingFunction.lintegral_eq_one`. For semisimple conjugation
descent the comparison applies to the ambient and centralizer orbital
integrals in Harish-Chandra, *Admissible invariant distributions on
reductive p-adic groups* (AMS, 1999), Lemma 3.9, printed pp. 23–25.
