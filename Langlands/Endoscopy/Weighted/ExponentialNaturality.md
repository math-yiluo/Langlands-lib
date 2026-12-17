# Restricting the exponential and the prime bound

`ExponentialNaturalityStatement` isolates the functoriality used in
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.1, p. 141,
and in the passage to the Levi and the connected centralizer in §4.2,
p. 142. The statement uses the matrix predicates of `LocalExponential` over a
characteristic-zero nonarchimedean local field $F$.

For a homomorphism $i:H\to G$ of affine group schemes, topological nilpotence
of $X$ implies that of $di(X)$, and the exponential graph sends $(X,g)$
to $(di(X),i(g))$. Indeed each matrix representation of $G$ restricts along
$i$, with the same matrices on the corresponding inputs. For conjugation by
$a\in G(F)$ the statement gives the two implications explicitly, with
$\operatorname{Ad}(a)X$ and $aga^{-1}$. The assertion concerns the graph
and does not require existence of exponentials for arbitrary affine groups.

If $G$ is locally of finite type and $i$ is a closed immersion,
`WaldspurgerGroupBound F G` implies `WaldspurgerGroupBound F H`. Every split
torus included in the geometric fibre of $H$ also embeds in that of $G$,
and the Lie dimension cannot increase under a closed embedding. Thus the
same prime bound applies when the subgroup is a Levi or a connected
reductive centralizer. This file states the implications.
