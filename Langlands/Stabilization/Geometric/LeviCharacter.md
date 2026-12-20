# The product character in global Levi vanishing

`Langlands.Stabilization.Geometric.LeviCharacterStatement` isolates the
subgroup argument of J. Arthur, *A stable trace formula I. General expansions*,
§9, pp. 117–119 and 126–129, especially (9.3), Lemma 9.3 and (9.14).
It also states the resulting cancellation for one finite sum.

## Statement

In a commutative group $H$, let $C_i$ be subgroups indexed by a finite
set, $A_i\le C_i$, and $Z\le D\le T=\bigcap_i C_i$. The group
`LeviCharacterQuotient C D` is $T/(D\cap T)$, hence $T/D$ under the
inclusion hypothesis. Suppose that
$$
  Z\subseteq A_i\Big(\bigcap_{j\ne i}A_j\Big)
  \quad\text{for each }i.
$$
Let $\chi_i:C_i\to\mathbb C^\times$ be characters trivial on $A_i$.
Assume their product is trivial on $D$ and at least one $\chi_i$ is
nontrivial on $Z$.

* Given any tuple $(z_i)$ in $Z$, there is a single $x\in T$ such that
  $xz_i^{-1}\in A_i$ for every $i$.
* There is a nontrivial character $\psi$ of $T/D$ with
  $\psi([x])=\prod_i\chi_i(x)$. For any finite enumeration by a `Fintype`
  instance on the quotient, a function $f:T/D\to\mathbb C$ satisfying
  $f(s)=\psi(s) f(1)$ has sum zero.

For the first assertion write $z_i=a_i a^i$ with $a_i\in A_i$ and
$a^i\in\bigcap_{j\ne i}A_j$. Then $x=\prod_i a^i$ has the desired
cosets. In particular $\psi([x])=\prod_i\chi_i(z_i)$ as in (9.14).
Choosing a single coordinate on which the character is nontrivial proves
nontriviality of the product on the quotient. Translation by such a class
multiplies the sum by a scalar different from one and preserves its value.

For example, take $C_1=C_2=H=\{\pm1\}^2$, let $A_i$ be the two coordinate
axes, and let $Z=D$ be the diagonal. Use the second coordinate as $\chi_1$
and the first as $\chi_2$. The product is trivial on the diagonal and takes
the value $-1$ on the other coset, so the two summands cancel.

## Relation to the global argument

In (9.3) take $H=Z(\widehat R_{\rm sc})^\Gamma$,
$C_i=Z(\widehat L_{i,\rm sc})^\Gamma$, $A_i=C_i^\circ$,
$D=\widehat Z_{\rm sc}^\Gamma$ and $Z=D\cap H^\circ$.
The characters are restrictions of the local component group characters
of p. 118. Arthur obtains the subgroup containment from the nonzero
splitting coefficient, triviality on $D$ from global compatibility, and
nontriviality on $Z$ from failure of Levi correspondence. A summand in
(9.4) satisfies the transformation law by the transfer-factor comparison
of Lemma 9.2 and linearity. The same calculation applies to the spectral
sum on p. 129. These geometric and arithmetic inputs and finiteness of
the quotient require separate justification in the application.

Two readings of the printed argument follow from the calculation. On
p. 127 the image of $a^i$ in $ZA_j/A_j$ can differ from the identity
only for $j=i$, where it is the class of $z_i$. The text prints $j=1$.
On p. 128 the appeal to nontriviality uses Lemma 9.3. Lemma 9.2, cited
there, supplies the transformation of the transfer factors. The Lean
module states the group-theoretic result.
