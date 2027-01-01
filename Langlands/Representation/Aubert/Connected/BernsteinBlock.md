# Cohomological duality from a Bernstein component to its dual

`Langlands.Aubert.General.RationalPointFamily.RationalBernsteinBlockStatement`
uses a connected reductive group $G$ over a nonarchimedean local field, a
maximal split torus $T$ and a generic cocharacter. It takes the actual standard
family from `Jacquet.standardBernsteinFamily`. The representation category
is that of smooth complex representations of $G(k)$ with the rational point
topology, in the universe of `aubertReps`.

One involution $\delta$ of the inertial classes must satisfy
`IsBernsteinDualityOnInertia` and work for all blocks simultaneously. Fix a
class $s$ and put $d=\operatorname{rank}T-t$, where $t$ is
`rationalBernsteinComponentSize` at $s$. For every finite-length $X$ in the
block `bernsteinBlockProperty` at $s$, the assertion is that

* regular Ext in degree $n$ vanishes for every $n\ne d$,
* regular Ext in degree $d$ has finite length and lies in the block at
  $\delta(s)$.

Both Ext groups are computed by `rationalRegularExt` in smooth representations.
The block test applies to all irreducible subquotients. The definition makes
no semisimplicity assumption. The module `BernsteinComponent` relates $d$ to
the rational character rank of every inducing Levi for that class. This
file states the block comparison without proof.

## Origin and component convention

Bernstein, *Representations of p-adic Groups*, notes by Rumelhart,
§5.1, Theorem 31, p. 100 (`bernstein-rumelhart-1992-representations`),
gives the vanishing and finite length and uses the same component symbol on
both sides. With the right action converted to a left action by inversion,
part (3) requires the dual cuspidal representation. We therefore specify
the output label by $[M,\rho]\mapsto[M,\rho^\vee]$, allowing distinct
classes. The quotient convention is Renard, *Représentations des groupes
réductifs p-adiques*, 9 July 2026 version, VI.7.1, printed pp. 180–181
(`renard-2026-representations-groupes-reductifs-padiques`). This refinement
keeps the inertial information that is forgotten in the support-size statement.
