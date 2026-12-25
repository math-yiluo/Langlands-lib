# Proof of orbital separation

`Langlands.Stabilization.Geometric.orbitalSeparation` proves
[`OrbitalSeparationStatement`](OrbitalSeparation.md): under orbital local
variation and the discreteness hypothesis `GeometricTests.DiscreteIndices`,
one test takes the value one at a chosen index of $E$ and zero at every
other index of $E$, for an arbitrary family of bases $B_p$ of the spaces
$U_p$. This is the passage from tests to individual coefficients in James
Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, proof of Proposition 10.3, §10, p. 138).
The proof is algebraic and uses nothing beyond the fields of
`DistributionBasis` and the two hypotheses.

## Vanishing away from the locus of a part

`evaluate_block` writes a distribution $d\in U_p$ through its coordinates
in any basis $C$ of $U_p$:
$$
 d(f)=\sum_{k\in\operatorname{supp} C^*(d)} C^*(d)_k\,C_k(f).
$$
`vanishes_away` applies this to the invariant basis $A_p$. By the field
`supported`, each $A_{p,i}$ vanishes on the tests whose support misses a
finite union of classes with semisimple class $s(p,i)$. Since
$s(p,i)\in p$ by `liesOver`, that union lies in the locus `ζ.locus V p`,
the set of points of classes over members of $p$. Hence every $d\in U_p$
vanishes on a test whose support is disjoint from the locus of $p$.

## Separation inside one part

Write the chosen index as $(p,j)$. `separate_part` constructs a test $f$
with $B_{p,i}(f)=\delta_{ij}$ for every $i$ with $(p,i)\in E$.

The functionals $B_{p,i}$ are linearly independent in the algebraic dual
of the test space, as the image of a basis under the injective inclusion of
$U_p$. In particular $B_{p,j}\ne 0$, so some test $g$ has
$B_{p,j}(g)\ne 0$, and by the previous section the support of $g$ meets
the locus of $p$. The support of $g$ is bounded, so `DiscreteIndices`
makes the set of indices of $E$ whose part's locus meets it finite; all
indices of $E$ over $p$ belong to it. Thus only finitely many $i$ satisfy
$(p,i)\in E$.

`separate_finite` handles this finite set $s$. The span $W$ of the
functionals $B_{p,i}$ with $i\in s\setminus\{j\}$ is finite-dimensional
and, by linear independence, does not contain $B_{p,j}$. A
finite-dimensional subspace of the dual equals the annihilator of its
preannihilator (`Subspace.dualCoannihilator_dualAnnihilator_eq`), so some
test in the preannihilator of $W$ has nonzero value at $B_{p,j}$.
Rescaling gives value one at $j$ and zero at the other members of $s$.

## Variation on a bounded set

`vary_basis` transfers orbital local variation from the invariant basis to
the basis $B$. Applied at $p$ to the test $f$, `LocalVariation .orbital`
gives a bounded set $X$ such that, for every finite set of invariant
indices, some test $g$ supported in $X$ reproduces the values of $f$ at
the indices over $p$ and vanishes at the other listed indices. Given a
finite set $S$ of indices $(q,i)$ of the basis family $B$, list all
invariant indices $(q,a)$ in the coordinate supports of the expansions
of the $B_{q,i}$ in $A_q$. By `evaluate_block`, $B_{q,i}(g)$ and
$B_{q,i}(f)$ are the same linear combinations of the listed invariant
values, so $B_{q,i}(g)=B_{q,i}(f)$ when $q=p$ and $B_{q,i}(g)=0$
otherwise.

## The separating test

Take $X$ for the test $f$ of `separate_part`. By `DiscreteIndices`, the
set of indices of $E$ whose part's locus meets $X$ is finite; adjoin
$(p,j)$ and apply `vary_basis` to the resulting finite set $S$. Let $g$ be
the resulting test, so its support lies in $X$. For $y=(q,i)\in E$:

- if $y\in S$ and $q=p$, then $B_{p,i}(g)=B_{p,i}(f)=\delta_{ij}$;
- if $y\in S$ and $q\ne p$, then $B_{q,i}(g)=0$, and $y\ne(p,j)$;
- if $y\notin S$, then $y\ne(p,j)$ and the locus of $q$ misses $X$, hence
  misses the support of $g$, so `vanishes_away` gives $B_{q,i}(g)=0$.

So $g$ takes the value one at $(p,j)$ and zero at every other index of
$E$. The order matters: local variation supplies $X$ from $f$ alone, so
the finite set $S$ can be chosen after $X$, and the support bound on $g$
controls every index of $E$ outside $S$.
