# Existence and uniqueness of the successive toral label

`Langlands.Endoscopy.Weighted.toralAlgorithm` proves
[`ToralAlgorithmStatement`](ToralAlgorithm.md). For the given `GradedField K k`,
assume that the order of the ambient Weyl group is a unit in $k$. Every
ambient regular toral vector over $K$ has a label in the graph
[`HasToralLabel`](ToralLabel.md). The label is admissible and is unique
among all lists in that graph.

The graph expresses the construction of $\widetilde\zeta_F$ in
J.-L. Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §7.1, pp. 1809–1811
(`waldspurger-2009-changement-integrales-ponderees`, SHA-256
`583f1ed637c67f873e3d085b185cbc47efc7767b38c845a674df406e03e4ff51`).
The proof works on toral representatives, before passing to Weyl orbits or
Galois fixed points. It uses only the supplied additive reductions, with no
surjectivity or compatibility with multiplication required.

## Finding the leading pair

For a nonzero vector $X$, `leading_exists` minimizes the valuation of
$X(\chi)$ over a finite integral basis of the character lattice. At least one
basis value is nonzero, so the minimum $r$ is finite. Since the depth piece
is an additive subgroup, every integral linear combination still has value
in that piece. Composing $X$ with reduction at depth $r$ gives the vector
$Z$. The reduction kernel gives

$$
 Z(\chi)=0 \quad\Longleftrightarrow\quad v(X(\chi))>r.
$$

In particular, the minimizing basis character witnesses $Z\ne 0$.
Conversely, for any leading pair some character has nonzero reduction and
therefore attains the depth. Each of two candidate depths is thus bounded
above by the other. Their reductions agree character by character. Attainment
also gives the denominator condition by `GradedField.tame`.

## Projection by the integral Weyl trace

For an active set $S$, put $W_S=\texttt{leviWeyl}\ D\ S$ and $n=|W_S|$.
By `leviWeyl_card_dvd`, $n$ is nonzero in $k$. It is also nonzero in $K$.
Indeed, the reduction of $1$ in degree zero is nonzero by the kernel
condition. Additivity carries the sum of $n$ copies of $1$ to $n$ times
this nonzero element of $k$.

On integral characters form the sum
$T_S(\chi)=\sum_{w\in W_S} w\chi$. Left multiplication permutes the terms,
so $T_S(\chi)$ is fixed by the active reflections. Right multiplication by
the reflection of an active root $\alpha$ gives
$T_S(\alpha)=T_S(-\alpha)$. The lattice is torsion free, hence
$T_S(\alpha)=0$. On characters fixed by all the active reflections the sum
is multiplication by $n$. Consequently

$$
 Y=X-n^{-1}(X\circ T_S)
$$

agrees with $X$ on the active roots and kills the fixed characters. These
are the two clauses of `ToralProjection S X Y`.

If $U$ vanishes on the active roots, the reflection formula gives
$U(w\chi)=U(\chi)$ first for generators and then for the whole subgroup.
Thus $U(T_S(\chi))=nU(\chi)$. If $U$ also belongs to `derivedToral S`, the
left side is zero. This proves `derived_eq_zero` over either field. Over $K$
it applies to the difference of any two projections. Over $k$ it implies
that every nonzero derived vector is detected by some active root.

## Strict descent and increasing depths

Let $S'$ be the roots in $S$ on which $Z$ vanishes. By `derived_eq_zero`,
$Z$ lies outside the derived space for $S'$. That space is contained in the
one for $S$ by inclusion of root sets. The initial space is the whole toral
space, so $Z$ witnesses a strict drop even if the first coefficient is
central and $S'=S$.

Project onto the derived space for $S'$. Regularity on $S'$ persists because
the projection preserves the corresponding root values. Its next leading
vector, if any, kills characters fixed by those reflections because the
projected vector does. Hence it lies in the derived space for $S'$ and is
nonzero on some root there. The value on this root has valuation strictly
above $r$ by the old reduction kernel. A next depth at most $r$ would force
the new reduction to vanish on every such root. This proves strict increase
in `ToralLeading.lt_next`.

After the first step, each nonzero leading vector belongs to the preceding
derived space and lies outside the new one. The active set must therefore
shrink strictly. `steps_exist` handles the first step separately and uses
well-founded induction on subsets of the finite root index set thereafter.
When the residual vector is zero, regularity on the remaining roots forces
that set to be empty. This argument includes the zero vector of a torus.

Finally `ToralSteps.properties` uses list induction to assemble the tame
depths, their pairwise strict ordering and the full `ToralFlag`.
`ToralSteps.unique` compares two lists directly. An empty list forces zero
residual vector, which rules out a leading pair. For two nonempty lists,
uniqueness of the leading pair identifies the remaining roots, and uniqueness
of the projection gives the same residual vector for the inductive comparison
of the tails. This comparison requires no prior admissibility of either list.
