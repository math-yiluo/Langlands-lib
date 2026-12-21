# Compactness modulo the Levi from a contracting radical

`ParabolicIncidenceStatement` applies the bounds of `RadicalBound` to
the compactness conditions used in `OrbitalSlices` and `UnitIntegrability`.
It is a derived criterion for the equisingular and shifted orbital
integrals of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.2, pp. 185–186, II.1.5, pp. 194–196 and II.4.5,
pp. 304–305. The module states it without proof.

## Incidence over a class neighborhood

Use the closed twisted chart $(y,n)\mapsto n\iota(y)$, contraction and
isolated radical stabilizers over $c$ of `RadicalBound`. The group $G$
and class space $C$ are locally compact Hausdorff. The twisted space $X$
is topological and Hausdorff, and $\pi:Y\to C$ is continuous. Assume
$G=HNK$ for a compact set $K$, and that conjugating $\iota(y)$ by an
element of $H$ yields $\iota(y')$ with $\pi(y')=\pi(y)$.

For compact $T\subset X$, `CompactIncidenceStatement` gives a compact
neighborhood $U$ of $c$ such that the following set in
$U\times H\backslash G$ is compact.
$$
 \{(a,Hg): \exists y,\ \pi(y)=a,\ g^{-1}\iota(y)g\in T\}.
$$
Indeed, write $g=mnk$. Absorb $m$ into $y$ and enlarge $T$ to the
compact image of $K\times T$ by $(k,x)\mapsto kxk^{-1}$.
`ConjugationBoundStatement` bounds the new $y$ and $n$ in compact sets
when the class is sufficiently close to $c$. Choose $U$ inside this
neighborhood. In the compact product of bounds for $(a,y,n,k)$ impose
$n\in N$, $\pi(y)=a$ and $(nk)^{-1}\iota(y)(nk)\in T$. These are closed
conditions. The image under $(a,y,n,k)\mapsto(a,Hnk)$ is exactly the
incidence set.

## Two applications

* `SliceIncidenceStatement` uses the unit coset and the Levi action in
  `LeviSlices`. Invariance of the class map gives the required absorption
  of $m$. The first projection of `LeviSlices.incidence` is proper on
  some class neighborhood since the domain is compact and the target
  Hausdorff.
* `UnitIncidenceStatement` uses a second twisted space with a group
  isomorphism onto $H$, an intertwining inclusion and a continuous class
  map invariant under twisted conjugation. Projecting the compact
  incidence set for the twisted unit to the second factor bounds the
  conjugators modulo $H$ for the chosen point. One can apply this to
  each shifted point satisfying the isolation condition, as required by
  `ShiftedUnitIntegrabilityStatement`.

The chart, contraction, decomposition and isolation hypotheses remain
explicit in both applications.
