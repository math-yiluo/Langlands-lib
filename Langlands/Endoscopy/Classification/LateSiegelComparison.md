# The simple comparison on the common Siegel image

`LateSiegelComparisonStatement` is a conditional form of the stable part
of Arthur, *The Endoscopic Classification of Representations*, Lemma 5.1.4,
pp. 258–259. This is the exceptional comparison used in the proof of
Lemma 7.3.2, p. 406. It concerns even standard degree and trivial
determinant character.

## Tests and inputs

Take a twisted Hecke system $B$ with its specialization at the linear
parameter $\psi$, and the same class expansions as in the
[simple comparison](LateSimpleIsolation.md). The inputs include separation,
injectivity of the class map, ellipticity and the rank bound on the lower
systems. For each simple datum $k$, `Tests J k` is its symmetric Hecke space
and `value ψ k` is the restriction of `B.contribution` with ambient class
map the identity. Write this form as $S_k$.

`Siegel.Pair` designates two distinct simple data $d,e$ with the trivial
character in the determinant system. It includes the determinant calculation
for $\psi$. In Arthur's application the two dual groups are symplectic and
special orthogonal. One supplies the orders $o_k\in\{1,2\}$ of the outer
groups and the consequence $\iota_d o_d=\iota_e o_e$ of (3.2.6). The maps
$L_d,L_e$ from the symmetric tests to $M$ are surjective linear maps. Here
$M$ represents the common image of transfer to the Siegel Levi. Its
identification and the order data are hypotheses. Existence of a distinct
pair in any particular rank is not asserted.

Fix a predicted linear form $T$ on the first test space, including the
stable multiplicity and sign. `matched` takes the projections of transfers
of one twisted test to all the endoscopic data. The prediction must take
value $T(f)$ at $d$ and satisfy `TwistedEvaluation`, including the linear
sum, vanishing of the other simple predictions, and lower-rank inputs at
nonsimple data. `Pair.Spans` requires all pairs $(f,g)$ with $L_d f=L_e g$
to be in the linear span of these projections. This is the independence
input for (5.1.10), together with availability of the evaluations on the
spanning tests. It is not a claim that transfers can isolate either simple
datum separately.

## Conclusion

Every remaining simple datum satisfies `Excluded` for $\psi$, including
vanishing of its stable contribution. There is a unique linear form
$\Lambda$ on $M$ with

$$
 S_d(f)=T(f)-o_d\Lambda(L_d f),\qquad S_e(g)=o_e\Lambda(L_e g).
$$

The assertion concerns the stable contributions themselves. It does not
compute the invariant discrete expansion on $e$ or assert $\Lambda=0$.
