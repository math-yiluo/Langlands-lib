# Detecting a Hecke character on places of degree one

`Langlands.Stabilization.Ordinary.Local.degreeOneHecke` proves
`DegreeOneHeckeStatement` by testing a sequence of principal idèles. The
argument gives the scalar restriction criterion used in the approach to
Arthur, *A stable trace formula III*, §8, pp. 120–121 and 127. It uses the
full local multiplicative groups at the test places.

## The hypotheses and where they are used

Here $\chi$ is a `HeckeCharacter K`, that is, an arbitrary continuous
homomorphism $C_K=\mathbb A_K^\times/K^\times\to\mathbb C^\times$. No
unitarity, finite order or algebraicity is assumed, and none is used: the
argument only evaluates $\chi$ and takes limits.

- Continuity of $\chi$ is used in three ways. It makes each local
  component $\chi_v$ continuous, which carries the local limits of the
  test elements to limits of character values. Through
  `HeckeFunctionalEquation.exists_finset_isUnramifiedAt` and
  `multiplicativeIntegralControl` it makes $\chi$ trivial on the local
  integral units outside a finite set of places, which is what allows a
  principal idèle to be evaluated by a finite product. Finally it makes
  the kernel of $\chi$ on the idèles a closed subgroup.
- The hypothesis is that $\chi_v=1$ on all of $K_v^\times$ for every finite
  place $v$ of prime absolute norm outside some finite set. The finite
  exceptional set is absorbed into the auxiliary set $B$ below, and the
  test elements are constructed to be units at the places of composite
  norm outside $B$. Places of prime norm inside $B$ are not used.
- Prime absolute norm, `Ideal.absNorm` of the prime being a prime number,
  is the condition of residue degree one over $\mathbb Q$. It enters only
  through the case distinction in `outside`: outside $B$, the hypothesis
  on $\chi$ covers the places of prime norm, and the translation property
  of `primitiveTranslate` covers the places of composite norm.

## A principal idèle approaching a prescribed block of components

Fix a rational prime $p$. Let $P$ consist of all finite places of $K$
whose residue characteristic is $p$. This set is finite by
`Langlands.GaloisRepresentation.finite_setOf_residueCharacteristic_eq`,
since $p\ne 0$. The lemma `mem_iff` tests whether a natural number belongs
to a prime ideal by reducing it in the residue field. It belongs exactly
when the residue characteristic divides it.

For any $a\in K^\times$, `primitiveTranslate` gives integral
$x,y$ with $y\ne0$ and $x=ay$. Outside a finite exceptional set, a prime
of composite absolute norm cannot divide either $nx+m$ or $ny+m$ if it
does not divide $n$. This holds simultaneously for all integers $m,n$.
Take a finite set $B$ containing those exceptions, $P$, the exceptional
places in the hypothesis on $\chi$, and the places where $\chi$ ramifies.
The set $B$ may depend on $a$.

`denominator` chooses a natural number $n$ prime to $p$ divisible by the
residue characteristics at every place in $B\setminus P$. Take
$m=p^{n+1}>n$. Consider
\[
  g_k=\frac{n^k x+m^k}{n^k y+m^k}.
\]
The formalization uses total division and replaces a zero result by the
unit $1$. The limits below are nonzero, so this convention has no effect
on them. For $v\in P$, division by $n^k$ gives $g_k\to a$ since
$|m/n|_v<1$. At every archimedean place and every $v\in B\setminus P$,
division by $m^k$ gives $g_k\to 1$ since $|n/m|_v<1$. The lemmas
`near_target`, `near_one` and `limit_character` give these limits after
application of the continuous local characters.

## Removing the other factors

At a place outside $B$ of prime norm the component of $\chi$ is trivial.
At one of composite norm, both integral expressions in the fraction are
units. Indeed, if $v\mid n^k$, then $v\nmid m^k$ since $v\notin P$.
Otherwise apply the translation property. Thus the value of the unramified
character at $g_k$ is one. `fixed_product` uses
`diagonal_multiplicative_product` and removes these factors, giving a
product equal to one over the archimedean places and $B$ for every $k$.
Taking limits yields
\[
   \prod_{v\in P}\chi_v(a)=1
\]
for every $a\in K^\times$ (`product_over_prime`).

## From the block to one place

The set $P$ is independent of $a$. By `IdeleDensity.denseRange_localDiagonal`
the product identity extends by continuity to arbitrary local units in the
sense of multiplicative groups $K_v^\times$ at the places in $P$. Vary a
single component to obtain its triviality. Varying $p$ gives triviality
at every finite place. The closed kernel on idèles also contains the
principal idèles. `IdeleDensity.eq_top_of_isClosed` with empty excluded set
makes this kernel the entire idèle group, and passage to the quotient
finishes the proof.
