# Approximation of norms by principal tensors

`Langlands.Stabilization.Ordinary.Local.torusNormClosure` proves
`TorusNormClosureStatement` by reducing to an approximation problem for one
idèle at a time.

## The idèle calculation

For a given idèle $x$ enlarge $S$ to a finite set $T$ by adding the places
where either $x$ or its inverse fails to be integral. Let $U$ be the places
over completely split places outside $V$. The lemma `BoundedApproximation.splitPlaces`
shows that $U$ contains almost every place of prime absolute norm. Hence
`boundedApproximation` applies at $T$ with this $U$.

For an idèle $y$ integral with integral inverse off $T\cup U$, restrict it to
infinity and $T$ and put ones elsewhere using `IdeleDensity.localIdele`.
The quotient of $y$ by this idèle satisfies `TorusNorm.away V S` by the
coordinate calculation `outside`. Consequently any additive-valued homomorphism
$\varphi$ as in the proof of `scalar` takes the same value on $y$ as on the
restricted idèle. This applies to $x$ and to every principal idèle in the
bounded approximation. Continuity of `localIdele` and $\varphi$ and density
at $T$ put $\varphi(x)$ in every closed set containing the principal values.

## Passage to tensors

Fix $d\in D$ and take $\varphi(x)=L(N(x\otimes d))$. For $a\in E^\times$,
its value at the principal idèle of $a$ is the localization of the principal
image of $N(a\otimes d)$, by equivariance of the embedding and naturality of
the norm. The preceding argument now puts every pure tensor norm in the
closure of the image of the invariant principal tensors. That closure is a
subgroup, so tensor product induction and additivity give the result for every
tensor.
