# Realizing a full-rank subgroup together with both refined quotients

`Langlands.Ngo.Counting.fullRankRefinement` proves
[`FullRankRefinementStatement`](FullRankRefinement.md), the geometric
construction used to apply Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Proposition 8.1.13 (p. 140) to a Frobenius-stable subgroup of
maximal rank. Write $P=G(\bar k)$, $B=\pi_0(G_{\bar k})$, $c:P\to B$ for
the component projection and $\sigma$ for geometric Frobenius on $P$.
The subgroup $A\le L(\bar k)$ is $\sigma$-stable and every $g\in L(\bar k)$
has a power $g^n\in A$ with $n>0$. The proof uses no cohomological input
and no separatedness hypothesis.

## The subgroup is a component lattice of finite index

* By [`pointComponents`](../../GroupScheme/FiniteFieldTorsorPoint/PointComponentsProof.md),
  $c$ is surjective and Galois equivariant. Evaluating the Galois action on
  $B$ at geometric Frobenius gives $\sigma_B$ with $c\sigma=\sigma_B c$.
  By [`neutralPoint`](../../GroupScheme/FiniteFieldTorsorPoint/NeutralPointsProof.md)
  every element of $\ker c$ has finite order.
* Since $Q$ is quasi-compact, the last equivalence of
  [`latticeGroup`](LatticeGroupProof.md) shows that $L(\bar k)$ is a
  component lattice: torsion-free, $\sigma$-stable, with image of finite
  index in $B$.
* [`componentLattice`](../../GroupTheory/ComponentLatticeProof.md), applied
  with these data, shows that $L(\bar k)$ is finitely generated.

The private lemma `componentLattice_of_pow_mem` then proves that $A$ is a
component lattice and that $A$ has finite index in $L(\bar k)$. Both
index claims use the private lemma `finiteIndex_of_pow_mem`: in a finitely
generated commutative group, a subgroup containing a positive power of
every element has finite index. Indeed the quotient is a finitely
generated torsion group, hence finite (`CommGroup.finite_of_fg_isMulTorsion`).

* $A$ is torsion-free because it embeds into $L(\bar k)$, and $\sigma A=A$
  is a hypothesis.
* For the image of $A$ in $B$, which is finitely generated, let
  $m=[B:c(L(\bar k))]$. For $b\in B$ one has $b^m=c(x)$ for some
  $x\in L(\bar k)$, and some $x^n\in A$ with $n>0$. Thus
  $b^{mn}=c(x^n)\in c(A)$.
* For the index of $A$ in $L(\bar k)$, the power condition is exactly
  the hypothesis on $A$, and $L(\bar k)$ is finitely generated.

## Realization and representability

* [`discreteLattice`](DiscreteLatticeProof.md) gives a discrete subgroup
  scheme $L'$ with $L'(\bar k)=A$. After rewriting $A$ as $L'(\bar k)$, the
  lattice condition, the finite index and the inclusion
  $L'(\bar k)\subseteq L(\bar k)$ refer to $L'$.
* [`latticeGroupExistence`](LatticeGroupExistenceProof.md) gives a
  commutative group scheme $Q'$, locally of finite type and quasi-compact,
  with a group quotient $q':G\to Q'$ by $L'$.
* [`latticeRefinement`](LatticeRefinementProof.md), applied to the
  finite-index inclusion, the quasi-compact geometric stabilizers and the
  quotient $\pi:X\to Y$, gives an orbit quotient $\pi':X\to Y'$ by $L'$
  and a unique $r:Y'\to Y$ with $r\pi'=\pi$. For this $r$ it gives
  finiteness of $r$, transfers local finite type and quasi-compactness
  from $Y$ to $Y'$, and gives the implication from separatedness of $Y$ to
  separatedness of $Y'$.

## The actions and the kernel torsor

* [`latticeAction`](LatticeActionProof.md), applied to $q'$ and $\pi'$,
  gives an action $b'$ of $Q'$ on $Y'$ for which $\pi'$ is equivariant over
  $q'$. Applied to $q$ and $\pi$, it gives an action $b_0$ of $Q$ on $Y$
  for which $\pi$ is equivariant over $q$.
* [`latticeTransition`](LatticeTransitionProof.md), applied to
  $L'\subseteq L$ and the two group quotients, gives $f:Q'\to Q$ with
  $fq'=q$, and for this $f$ finiteness, étaleness and surjectivity.
  Its last clause says: for every action $b$ of $Q$ on $Y$ for which $\pi$
  is equivariant over $q$, the map $r$ is equivariant from $b'$ to $b$
  over $f$, and `IsKernelTorsor b' f r` holds.
* Specializing that clause to $b_0$ gives `IsKernelTorsor b' f r`.
  Specializing it to an arbitrary compatible $b$ gives the equivariance of
  $r$ from $b'$ to $b$ over $f$.
