# Finiteness and the clopen polynomial cutoff

`admissiblePolynomialCut` proves `AdmissiblePolynomialCutStatement`, the
cutoff at one finite place for admissibility in the coefficient
convention of Arthur, *A stable trace formula I. General expansions*,
§1, pp. 15–16. The proof uses only the arithmetic of the number field
$F$ and the topology of its completions.

## Finiteness

For a scalar of $F$ consider its image in $\prod_{w\in S} F_w$. Let $U$
be the open neighbourhood of zero given by absolute value less than one
at the archimedean places and integrality at the finite places of $S$.
Let two scalars be integral outside $S$, with difference whose image
lies in $U$. The difference is integral at every finite place: inside
$S$ by the choice of $U$, outside $S$ by hypothesis. It has absolute
value less than one at every archimedean place, since all of them lie in
$S$. The number field lemma
`eq_zero_of_forall_mem_adicCompletionIntegers_of_forall_lt_one` makes
the difference zero.

By continuity of subtraction, each point of $\prod_{w\in S} F_w$ has an
open neighbourhood $W$ with $a-b\in U$ for all $a,b\in W$. Such a $W$
contains the image of at most one scalar integral outside $S$. A finite
subcover of a compact set by these neighbourhoods shows that the compact
set contains the images of only finitely many scalars integral outside
$S$.

`finite_polynomials` applies this to the coefficients of degree
$0,\dots,d$, where $d$ bounds the degrees of the components at $v$ on
$C$. The map $F\to F_v$ is injective, so a global polynomial and its
image at $v$ have the same degree. Hence every polynomial localizing
into $C$ has degree at most $d$, and it is determined by its
coefficients of degree at most $d$. For a polynomial integral outside
$S$, each coefficient is integral outside $S$ by
`diagonalPolynomial_integral_iff`. The image of its coefficient of
degree $n$ lies in the compact set that bounds the coefficients of
degree $n$ on $C$. The vector of the first $d+1$ coefficients is
therefore injective on the polynomials in question, with values in a
finite product of finite sets.

## Clopen separation

Let $B$ consist of the zero polynomial together with the polynomials
which localize into $C$, are integral outside $S$, and whose trailing
coefficient is not a unit at some finite place outside $S$. By the first
part $B$ is finite. Admissibility of the localizations of $A$ makes $A$
and $B$ disjoint. No element of $A$ localizes to the zero tuple, and the
trailing coefficient of an element of $A$ integral outside $S$ is a unit
at every finite place outside $S$.

Let $p\in A$ and $q\in B$. The map $F\to F_v$ is injective, so the
coefficient sequences of $p$ and $q$ at $v$ differ at some index $n$.
Consider the sequences whose term of index $n$ lies in the open ball
about the $n$-th coefficient of $p$ whose radius is the valuation of the
difference of the two $n$-th coefficients. This set is clopen, since a
ball for the valuation of $F_v$ is clopen. It contains the sequence of
$p$ and excludes the sequence of $q$. Intersect these sets over
$q\in B$ and take the union over $p\in A$. Both families are finite, so
the resulting set $U$ is clopen. It contains the coefficient sequences
of $A$ at $v$ and excludes those of $B$.

The set of $x\in C$ whose component at $v$ has its coefficient sequence
in $U$ is admissible. The archimedean places lie in $S$ by hypothesis.
The zero tuple is excluded because the zero polynomial lies in $B$. Let
a polynomial integral outside $S$ localize into this set. If its
trailing coefficient were not a unit at some finite place outside $S$,
the polynomial would lie in $B$. Its coefficient sequence at $v$ would
then be outside $U$, a contradiction.
