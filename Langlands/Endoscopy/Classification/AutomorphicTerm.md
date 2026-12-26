# A finite-place character in the discrete automorphic trace

`AutomorphicTermStatement` concerns one irreducible summand of the canonical
automorphic Hilbert space. It identifies a local character in traces on that
summand and realizes the model of the very same character inside the summand.
This is the single-representation step in forming the discrete spectral
expansion on product tests in Arthur, *The Endoscopic Classification of
Representations*, §7.4, pp. 418–420, and Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, §8.4, (8.4.3)–(8.4.7).

## The action and the term

Let $F$ be a number field and $G$ an affine connected reductive group scheme
locally of finite type over $F$. Use the right action
`RestrictionSplitCentre.canonicalL2RightAction` on
$L^2(A_G G(F)\backslash G(\mathbb A_F))$ with `canonicalMeasure`. Fix a
closed nonzero irreducible invariant subspace $P$ of this action, with the
induced Hilbert structure. The statement takes `[CompleteSpace P]` and
total disconnectedness of the finite-place groups explicitly.

For a finite place $v$ fix a topological group isomorphism
$e:L.X\longrightarrow G(F_v)$ with the point group of a `LocalGroup` $L$.
`LocalGroup.summandAt` is the action $\sigma$ on $P$ through the inclusion
of the $v$-factor composed with $e$. A `LocalGroup.AutomorphicTerm` is an
admissible irreducible smooth class $\pi$ of $L.X$ and an injective
intertwiner from `L.model π` into this action.
`AutomorphicTerm.toDiscreteTerm` retains $P$, this action and embedding,
and equips $P$ with its invariant positive Hilbert form. The number field
and ambient space have universe zero. The local group and the carrier of
its chosen smooth model have arbitrary universes `g` and `r`.

## Statement and derivation

Assume `SecondCountableTopology L.X`. There exists such a term $T$.
Every term for the same data has the same label. The embeddings need not
be unique. There is one function $C$ of bounded operators on $P$ such that
for every Schwartz–Bruhat function $f$ on $L.X$ and bounded operators $X,Y$
on $P$ satisfying

* $Xx=\int f(y)\sigma(y)x\,d\mu_L(y)$ with $\mu_L=$ `L.haar`,
* $Y$ commutes with $\sigma(y)$ for all $y$,
* $X\circ Y$ is trace class,

one has
$$
\operatorname{tr}(X\circ Y)
=\Theta_{T.\mathrm{toDiscreteTerm}.\mathrm{label}}(f)\,C(Y).
$$
Here `L.theta` uses this same Haar measure. In particular the formula
applies to the tests supported on `L.identity` in `LateComparison`.

This statement combines `TraceFormula.L2Factorization.exists_finite_factor`
with `finitePlaceFactorOccurrence`, transports the resulting representation
to $L.X$ and to the chosen model, and applies
`TraceFormula.IsotypicTrace.isotypic_of_occurrence` and
`TraceFormula.IsotypicTrace.exists_trace_factorization` to the restriction
of the adelic representation on $P$. The factor $C$ is uniform in $f$ and
$X$. The statement imposes no linearity or independence condition on it.

## Scope of the application

The global group here is connected. For a special orthogonal group this
gives a factor on its own local points. Passing to the full orthogonal
group, comparing measures and grouping outer orbits require additional
arguments. Selecting the summands of a specified Hecke fibre, expressing
auxiliary tests as commuting operators with trace-class products, and
identifying their factors on a common independent family are also separate
steps. No local packet membership or unitarity of a proposed packet enters
the hypotheses.
