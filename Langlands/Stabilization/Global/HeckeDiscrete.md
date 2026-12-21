# Global discrete trace of a transferred Hecke class

Arthur, *The Endoscopic Classification of Representations*, §3.3, pp. 144–145, specializes the invariant distribution in (3.3.12) and gives the spectral expression for (3.3.15). In §3.4, pp. 147–148, the term for $M=G$ is a trace of right convolution on the discrete subspace, denoted by $R^G_{\mathrm{disc},\psi}$ in (3.4.5) at the pair $(t(\psi),c(\psi))$. `HeckeDiscreteStatement` gives a level-independent construction of the trace and its level expansions for an ordinary group on the canonical automorphic quotient. It applies to a specified fibre even before the exhaustion of the discrete spectrum by parameters.

## The selected space

`HeckeDiscrete X` supplies reductivity, the ordinary automorphism, trivial central subgroup and twisting characters, integrability of the tests and joint spectral labels at every admissible level. Fix a map $q$ on compatible Hecke classes, a radius $t$ and a value $c$ of the target type. In (3.4.5) the map is transfer to the ambient general linear group. For each admissible $S$ use the whole fibre

$$
T_S=\{a\mid \operatorname{radius}(a)=t,\quad q([\operatorname{family}(a)])=c\}.
$$

`parts q t c` is the union, over all such $S$ and $a\in T_S$, of the sets of isotypic parts `ordinaryParts` of the canonical right action. A part that occurs at several levels enters the union once. `operator q t c f` is the compression of the full Haar integral of the right action against $f$ to the closed span of these parts.

## Hypotheses and statement

Assume `HeckeLevelsStatement` and trace class of this global compression on every test. The condition `Covers` has two clauses at each admissible level.

1. Distinct pairs in $T_S$ select disjoint sets of isotypic parts.
2. Every part in the union having nonzero vectors fixed by the outside subgroup at $S$ occurs for a pair in $T_S$.

This is a condition on the given spectral labels. It does not assert that any particular transferred class comes from a global parameter.

The statement asserts that there is a unique complex linear form on the global test space satisfying `IsTrace`, which evaluates it as the trace of `operator` on every test. For any linear form this condition is equivalent to `AtLevels`. The latter gives, for every level test, trace class of every selected compression in the fibre and equality of its trace with `ordinaryTerm`. Both the compression traces and the selected terms have sum equal to the value of the form on that test.

The trace-class hypothesis allows the isotypic sum of `DiscreteTwistedTraceStatement` with the identity twist on the global space and on each selected subspace. On a level test, left invariance makes the trace on an isotypic part equal to its trace on the outside fixed vectors. Thus parts omitted at this level contribute zero. Disjointness allows regrouping the sum by $T_S$. In the reverse direction every global test lies at an admissible level. No choice of one level for all tests, vanishing of proper terms, or separation of individual infinitesimal characters by the test space is required.
