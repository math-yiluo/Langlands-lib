# Numerical invariants over the constant field

Let \(p\colon E\to\operatorname{Spec} k\) be a proper integral scheme over a
field. The global functions \(\kappa=\Gamma(E,\mathcal O_E)\) form a field
finite over \(k\). `constantFieldOfProperIntegral` equips the existing ring
of global functions with this field structure using
`Scheme.isField_globalSections_of_universallyClosed`. Finiteness follows
from `Scheme.finite_globalSectionsRingHom_of_isProper`.

The canonical morphism \(q\colon E\to\operatorname{Spec}\kappa\) is
`E.toSpecΓ`. Naturality of the map to the spectrum of global sections gives
\(p=q\mathbin{\gg}\operatorname{Spec}(\kappa/k)\), and separatedness of
\(\operatorname{Spec}\kappa\to\operatorname{Spec}k\) gives properness of
\(q\). Under `Scheme.ΓSpecIso`, the map from \(\kappa\) to the global
functions of \(E\) induced by \(q\) is the identity.

For a sheaf of modules \(L\) on \(E\), `degree_eq_finrank_mul` subtracts the
two Euler characteristic comparisons in `CurveConstantField` to get
\(\deg_k L=[\kappa:k]\deg_\kappa L\). On a proper curve with \(L\)
invertible this is the usual degree. The first cohomology dimension of
\(\mathcal O_E\) also scales by \([\kappa:k]\).
`exists_constantField_genus_zero_degree_neg_one` cancels this positive
integer in the two identities. If \(H^1(E,\mathcal O_E)\) has
\(k\)-dimension zero and \(\deg_k L=-[\kappa:k]\), then the corresponding
values over \(\kappa\) are zero and \(-1\).

This is the constant-field calculation used for the normal line bundle
of an integral vertical Cartier curve in the Stacks Project, version
ed88ff78, *Semistable Reduction*, Lemma 11.5 (tag 0CA6, p. 42).
The Lean calculation uses scalar restriction for cohomology
on the same scheme and applies over inseparable extensions as well.
[Lemma 11.5](https://stacks.math.columbia.edu/tag/0CA6)
