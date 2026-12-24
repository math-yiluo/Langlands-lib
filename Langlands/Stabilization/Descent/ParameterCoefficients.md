# Geometric coefficients at a global stable parameter

This module implements Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.1.9–10, pp. 767–769, in the
same distribution coordinates as `GeometricCoefficients`. Fix the
number field, set of places and component used there.

## Invariant contribution

`Input.GlobalClass` indexes sets of rational twisted conjugates of
a semisimple point over the number field. `Input.Parameters` takes
the invariant distribution of VI.2.3 for each such class \(C\).
The stable class containing \(C\) has to be the stable orbit of
every representative. Its image by the supplied injection \(\chi\)
of VII.1.2 (pp. 751–752) is `label C`. Thus the sum
\[
 A(V,\mathcal X,\omega)=
 \sum_{\chi(\operatorname{st}(C))=\mathcal X} A(V,C,\omega)
\]
in `Input.Parameters.invariant` is zero for an empty fibre. It
counts each rational conjugacy class once, even when there are
several in the same stable class.

The local rational class `atV C` must contain the diagonal image
of each representative. The local injections and the changes by
restriction give `chiV` and `loc` as in VII.1.4 (p. 757). The
compatibility of these maps and the formula of VI.2.7 (pp. 641–642)
for the local rational coefficient are separate from the definition.

## Endoscopic terms

`System.Parameters` uses the endoscopic family already indexed in
`System`, with changes `norm` and `localNorm` of VII.1.7(1)
(pp. 763–765) in global and local pinned coordinates. These changes
and the stable class injections are inputs. Their geometric
realization is required in applications.

For a lower family \(d\) the term at \(\mathcal X\) is
\[
 i(\widetilde G,\widetilde G')\,
 \operatorname{transfert}\!
 \left(\sum_{\mathcal X'\mapsto\mathcal X}d(\mathcal X')\right).
\]
`Term.weightedMap` uses the existing `Coefficient.mwCoefficient`,
the section of the quotient of tests by the stable kernel, and
the dual of `Term.transfer`. For stable distributions the choice
of section has no effect. The sums on parameter fibres and on
global rational classes use `finsum`, which returns zero on
infinite support. The formulas of VII.1.9–10 use finite support
on each of these fibres. Such finiteness must be checked separately.

`System.Parameters.SA` subtracts the sum over proper data from
the invariant contribution by well-founded recursion on
\(\dim G_{\mathrm{SC}}\). `System.Parameters.AE` sums the transferred
terms and adds this stable coefficient itself in the quasi-split
inner case, implementing the remark after VII.1.10(3). Stability
and dependence on the hyperspecial choices remain assertions about
the resulting distributions.
