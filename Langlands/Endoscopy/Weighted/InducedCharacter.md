# Character of an induced Levi parameter

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Definition 16.1 and the class decomposition in the
proof of Proposition 16.3 (pp. 149–150), evaluates the endoscopic
parameter on the invariant of each rational class. This module states
the compatibility needed to do this in toral coordinates on the
ordinary side of Theorem 16.6 (p. 152).

Let `E : RootInduction ρ σ S M` have dual point $\kappa$ and let `U`
be a local Lie family on the ordinary side. For an endoscopic regular
parameter $b$, the base point of the ordinary class sum is
`U.y (E.image b)`. A geometric transporter $g$ carries this base point
to the chosen representative. `GeometricLie.classInvariant` uses
$g^{-1}\tau(g)$, and `OrdinaryChart.character` evaluates the inverse
dual point on its class. Equivalently the inverse transporter
$h=g^{-1}$ carries the representative to the base point, and
$h\tau(h)^{-1}=g^{-1}\tau(g)$. The inverse in the evaluation uses the
cup-normalized class coordinates of [OrdinaryEvaluation](OrdinaryEvaluation.md).
In those coordinates `E.inverseValue` is $y\mapsto\kappa(y)^{-1}$.

`E.IsCharacter U b w` requires that for *each* toral representative
$X$ of the $S$-orbit $b$ a chart for the ordinary base point over $X$
exists. In every such chart, a fixed dual point of the centralizer torus
must give $w$ on classes and its inverse must give `E.inverseValue` on
the entire transported cocharacter lattice. Using the smaller $S$-orbit
here retains the choice of endoscopic parameter over its image.

`InducedCharacterStatement E U` asks for existence and uniqueness of
this $w$ for every $b$ when the ordinary Levi is quasi-split. It makes
no integrality assumption on $b$. `IsCharacter.unique` chooses a toral
representative and one chart and applies `Evaluates.unique`. For the
trivial datum, `trivial_isCharacter` uses `OrdinaryChart.nonempty`
under the Weyl-unit centralizer assertion and `evaluates_one` in
each chart. This file does not prove general existence.
