# Character values of central torsion representatives

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 3.9.7,
describes a map from the components of the centre to inertia coinvariants.
`Langlands.Ngo.CentralTorsionStatement` is an elementary calculation for
using central representatives in the integral character test of §8.2.7.
It concerns the representative itself, leaving existence in each
integral component to a geometric argument.

Let $U\to K$ be an extension of fields and $T$ a split torus over $K$.
Choose isomorphisms $L$ and $C$ from the character and cocharacter
lattices of a based root datum to those of $T$, preserving the pairing.
For $p\in T(K)$, `chartValue L p x` is the value of the character $Lx$
on $p$. The following are equivalent.

* Each character value comes from a finite order unit of $U$, and
  every root has value one.
* There are a single finite order unit $\zeta\in U^\times$ and a
  cocharacter $y$ of the datum such that $p=(Cy)(\zeta)$ after extension
  of scalars and $\zeta^{\langle\alpha,y\rangle}=1$ in $U$ for each root
  $\alpha$.

In the intended application $U$ is the maximal algebraic unramified
extension and $K$ is the separable closure. Centrality here means the
root equations in this chart. No ambient group scheme is required.
