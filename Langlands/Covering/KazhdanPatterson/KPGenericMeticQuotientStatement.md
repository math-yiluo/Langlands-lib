# Generic quotients of metic inductions

`Langlands.KazhdanPatterson.KPGenericMeticQuotientStatement` is an internal local statement motivated by the component condition in `KPCuspidalGlobalCorrespondenceStatement`.

Let $F$ be a nonarchimedean local field of characteristic zero and $r=r'+1$.
Let $n>0$ be coprime to every integer from $2$ through $r$, as in the first part of `KPMezoAssumptionOne`. Suppose $\rho$ is a complex representation of $\mathrm{GL}_r(F)$ satisfying `IsKPMeticRepresentation n ρ`. Thus it is equivalent to a normalized induction of irreducible essentially square-integrable blocks whose central characters are trivial on $\mu_n(F)$. The induction can be reducible.

Suppose $q$ is a surjective intertwiner from $\rho$ to $\pi$, where `Whittaker.IsGeneric ψ r' π` includes irreducibility, admissibility and a nonzero Whittaker functional for the standard character attached to $\psi$. The conclusion is `IsKPMeticRepresentation n π`. The inducing blocks for $\pi$ may differ from those for $\rho$.

The reason for formulating this implication is that precomposing component maps with a surjection preserves their images. Thus the representation witnessing `IsKPMeticLocalComponent` need not itself be irreducible. The coprimality condition is designed to recover information about individual cuspidal factors. For a character value $z$ on $\mu_n(F)$, the equations $z^n=z^i=1$ force $z=1$ when $i$ is a segment length in the indicated range, and also when $i=1$. Applying this observation to a representation would require controlling the cuspidal support of both the induction and its generic quotient. This module states the implication and supplies no proof of it.
