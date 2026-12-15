# Changing the origin of a twisted space

The two propositions in `Langlands.Endoscopy.TwistedSpace` are statements.
The algebraic source is Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1 (2016), I.1.1, printed pp. 2–3, especially the formula
for $\operatorname{ad}_{gγg'}$ and the definition of $Z_G(γ)$ on p. 3.
The PDF `moeglin-waldspurger-2016-twisted-stabilization-1` has SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
The analytic comparison is a consequence of the coordinate formulas and
the Library's unweighted `TraceFormula.twistedOrbitalIntegral` convention.
It contains no assertion about MW's normalized or weighted distributions.

## Algebraic formulas

`ChartStatement` applies to any `TwistedSpace G X` and any $δ\in X$.
Write $c_δ(a)=aδ$ and $θ=\operatorname{ad}_δ$. The first three clauses are
$$δg=θ(g)δ,\qquad \operatorname{ad}_{aδ}=\operatorname{Int}(a)\circ θ,
\qquad c_{aδ}(b)=c_δ(ba).$$
Indeed $aδg=aθ(g)δ$ gives the new automorphism by writing the right side
as $(aθ(g)a^{-1})(aδ)$. The order of composition in Lean is
`(B.ad δ).trans (MulAut.conj a)`. In particular a point $bδ$ has coordinate
$ba^{-1}$ at the new origin, and the pulled back function changes by
right translation by $a$.

The next clauses identify $x^{-1}(aδ)x$ with $c_δ(x^{-1}aθ(x))$ and
conjugacy by **any** subgroup with `TraceFormula.IsTwistedConjugate` in
these coordinates. Injectivity of the chart identifies the full point
centralizer of $aδ$ with `TraceFormula.twistedCentralizer θ a`. At $δ$ the
centralizer consists of the fixed points of $θ$.

## Quotient measures

`OrbitalIntegralStatement` uses a topological group $G$ with Borel measurable
structure, a topological space $X$, and `B.IsTopological`. Now $c$ is the
homeomorphism `B.chartHomeomorph h δ` and $θ$ the topological automorphism
`B.continuousAd h δ`. The statement includes equality of the two centralizers
$H=Z_G(c(a))$ and $K=Z_G^θ(a)$, a topological group isomorphism $i:H\to K$
fixing the underlying elements, and a homeomorphism $j: H\backslash G\to
K\backslash G$ sending $Hx$ to $Kx$. These descriptions determine the maps.
For every complex function $f$ on $X$ the two descended orbit functions agree
pointwise after precomposition on the coordinate side by $j$.

The subgroup uses the induced measurable structure and both coset spaces
use their Borel structures. For an ambient measure $μ$, a right invariant
measure $m$ on $H$ and a quotient measure $ν$ satisfying
`QuotientIntegration.IsCompatible H μ m ν`, the statement asks for
compatibility of $μ,i_*m,j_*ν$ and for
$$\int_{H\backslash G} f(x^{-1}c(a)x)\,dν
=\int_{K\backslash G}(f\circ c)(x^{-1}aθ(x))\,d(j_*ν).$$
The two integrands must be integrable simultaneously. This is an equivalence
of integrability conditions for each $f$, with equality of total integrals
even outside that domain. There is no automatic convergence or choice of
Haar normalization. No measure on $X$ enters the formula.

The transport is the identity on the ambient group, so the compatibility
clause is the setting of `QuotientIntegration.isCompatible_map_equiv` with
ambient equivalence the identity. The integral and integrability clauses
come from the measurable equivalence associated to $j$. Applying the
statement in each chart compares two choices of origin through the same
intrinsic integral and the same original measures.
