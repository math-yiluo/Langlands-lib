# Local GL normalization on the L-parameter side

`GLNormalization.LClassNormalizationStatement` transports the pair comparison
of [`GLNormalization`](GLNormalization.md) to conjugacy classes of
$W_F\times\mathrm{SL}_2(\mathbb C)$ representations. The field, parameter
carrier and automorphic carrier have independent universes. The statement has
two parts, one independent of any correspondence and one conditional on a
family satisfying `Correspondence.IsFullCorrespondence`.

## Source and scope

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.1 on basic notation, §1.5 p. 19 and
Appendix F.1–F.4 pp. 202–207 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`),
give the class convention and the switch between the two normalizations.
F.1 compares Euler factors, F.2 explains reciprocity, F.3 uses the same
additive character and Haar measure on passing to the dual, and F.4 gives
the five compatibility conditions and the two formulas for the inverse
correspondence. The Lean statement is a derived formulation for the Library's
nonarchimedean local fields and its existing predicates for factors. It makes
no existence claim for a full correspondence or a new local-constant system.

## Geometric coordinates and factors

For an L-class $X$ let $D(X)$ denote `geometricPair F X`. This forgets the
rank and parameter conditions after taking the geometric graph and the
upper-root derivative as in [`LocalWeilDeligne`](Parameter/LocalWeilDeligne.md).
The graph uses the norm at $w^{-1}$ from `padicNorm`. The only special linear
factor here is the Deligne factor. The ordinary contragredient $X^\vee$ takes
inverse transpose on the entire product. In pair coordinates its monodromy is
$-N^t$ as in `WeilDeligneRepresentation.dual`.

`FactorsOnDuals` identifies the Artin Euler factor of $D(X),D(Y)$ with the
geometric pair factor of $D(X^\vee),D(Y^\vee)$, and with the geometric
Euler determinant for $D(X^\vee\otimes Y^\vee)$. It also identifies the
Artin epsilon predicate with the geometric one on those two dual pairs for
every supplied system, additive character and proposed coefficient and
exponent. `IsArithmeticPairEpsilonFactor` retains the base restriction and
self-dual measure conditions of the common-closure definition.

## Transporting a family

For a native family $c$, `onLClasses` composes $c$ with `localWDClass`.
`ComparisonOnL` requires rankwise bijectivity of this family and the one
obtained from `artinMap F c`. It uses a single geometric reciprocity candidate
$e$ and the square `ReciprocitySquare F e c`. The four conditions in
`OperationsOnL` involve the explicit character class pulled back by
reciprocity, its twists, the central action by the determinant, and the
smooth contragredient. They use $e$ on the geometric side and the inverted
reciprocity on the Artin side. `FactorsOnL` requires the geometric and Artin
factor clauses for the same system over $e$ and every nontrivial additive
character. The automorphic predicates include existence of a self-dual
measure and comparison for each such measure. In particular the Artin clause
uses a common measure for both factors.

The Artin family at $X$ is the geometric family at $X^\vee$, and gives a
smooth dual of the geometric output at $X$. In the direction of F.4 the
inverse equivalences `recL` satisfy
$$
\mathrm{rec}_A(\pi)=\mathrm{rec}_D(\pi)^\vee=\mathrm{rec}_D(\tau)
$$
whenever $\tau$ is a smooth contragredient of $\pi$.
