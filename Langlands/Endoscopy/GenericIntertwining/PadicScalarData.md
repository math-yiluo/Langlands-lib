# Arithmetic choices in the p-adic classical product

`PadicScalarDataStatement` supplies the arithmetic data for the p-adic case of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. The real and complex operator identities are treated separately.

Fix a p-adic field $F$, a finite intermediate field $E$ in its chosen closure and an additive character on $E$. `PadicClassical.Constants` includes normalized reciprocity and a compatible local epsilon system over the common closure, a self-dual measure, a geometric Frobenius and a Weil element mapping to $-1$ over $E$. The assertion gives existence and identifies the first two entries with any other such system. It makes no uniqueness assertion about the lifts.

The split rank-one data use `PadicClassical.Splitting.split`. For every intermediate $L$ containing $E$ with $[L:F]=2[E:F]$, the statement also produces a quadratic splitting with upper field exactly $L$. This includes a self-dual measure for the trace character and a nontrivial continuous sign with kernel the Weil subgroup for $L$. The application must specify which field splits the diagram of the given group.
