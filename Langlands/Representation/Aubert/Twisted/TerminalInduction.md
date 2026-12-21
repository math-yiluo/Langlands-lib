# Lifting the terminal comparison from one support

This module treats the two-support case of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix B,
Proposition B.3.2(2b). The connected input is in the form of Theorem B.2.3(5) on a
support where the connected duality is realized by the ordinary terminal quotient.
The lifting argument is internal. It uses the signed action from §§B.4–B.5.

Write $T$ for the connected terminal functor at degree $k$ and $\widetilde T$ for its
signed extension. For $A$ on the full group, let $i:B\to A|_H$ and $r:A|_H\to B$
model one of two exchanged supports, so $ri=1$ and $ir=p$. Under the canonical
restriction isomorphism $e:\widetilde T(A)|_H\simeq T(A|_H)$, the new inclusion and
retraction are $e^{-1}T(i)$ and $T(r)e$. `SupportModel.send` proves the retraction
and projection identities by functoriality. `TerminalData.mapModel` takes the
projection to be `mapSupport`, with the actual signed action on the quotient.

Given an equivalence $b:T(B)\to B'$ for a model of a target support, `compare`
extends it uniquely using the two outside involutions. The extension includes the
orientation of the source through its involution. No condition on that orientation
or on the parity of $k$ is imposed. `map_inclusion` uses naturality of restriction to
compute the effect of a map of the original full representations on the first
inclusion. `compare_natural` proves that a commutative square on these first
supports gives a commutative square of full-group maps by `SupportModel.hom_ext`.

`compareInduction` specializes to smooth induction for two subgroups $P,Q$ contained
in the open subgroup $K$ of index two. Use $Q$ opposite to $P$ and the two normalized
coefficients for the application to opposite parabolic induction. The ordinary
terminal comparison on the two inductions **on $K$** is the sole isomorphism input.
The degree and normalization must be chosen to realize that input. The result
constructs the comparison on the full group and does not assume a comparison on
the second support. The case of a parabolic containing the outside involution has
a single restriction model and is outside this argument.
