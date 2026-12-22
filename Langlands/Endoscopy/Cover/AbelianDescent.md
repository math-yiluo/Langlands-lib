# When the cover descends to the abelianization

`AbelianDescentStatement` expresses the criterion of T. Kaletha, *Covers
of reductive groups and functoriality*, arXiv 2209.14357v2, Fact 2.4.1,
Proposition 2.4.2, Corollary 2.4.3 and the cokernel calculation of Remark
2.4.4, pp. 26–27 (`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).
It is formulated for the topological groups in the construction. It
concerns descent given a lift and does not identify the dual of the
obstruction by Weil cohomology as in Proposition 2.4.5.

## The two exact rows

Write $D$ for the central extension $K\to X\to G$ with compact kernel,
and $R$ for $U\to G\to C$. Both are topologically exact. Here $G$ stands
for the rational points, $H$ for the simply connected points, $U$ for
their image, and $C$ for the abelian cokernel. Thus $K$ denotes the
covering kernel, while the kernel called $K(F)$ in §2.4 is $\ker p$ in
this notation. The map $p:H\to U$ is an open quotient map and the lift
$i:H\to X$ is continuous, with projection the composite of $p$ and the
inclusion of $U$. All topology and separation assumptions on the rows
are explicit in the statement.

`AbelianCokernel i` means every commutator in $X$ lies in the image of
$i$. It implies normality and commutativity of the quotient.
`PresentationCokernel` asserts it for the actual `TorusPresentation.scLift`
of Construction 2.3.3. It persists under surjective reparametrization of
the source, such as the identification of the simply connected points
in `IsAdmissiblePresentation`, and under `changeKernelMap`, including the
passage from (2.1.2) to (2.1.1).

## Criterion

The preimage of the covering kernel under $i$ is exactly $\ker p$. The
following are equivalent under the stated hypotheses.

* $i$ is trivial on $\ker p$.
* The extension descends to $C$. `Descends` allows any central topological
  extension of $C$ by $K$ with the indicated topological pullback
  identification over $G$ and under $K$. Its middle group is taken in
  the universe of $X$.
* Every continuous $z:K\to S^1$ admits a continuous genuine character
  on the pushout along $z$, with values in $\mathbb C^\times$.

When the obstruction vanishes, `DescendsBy` gives a locally compact
Hausdorff abelian middle group with the open quotient map from $X$ and
kernel $i(H)$. This applies in particular when $p$ is injective.

## Classical inputs

`Group.IsPerfect H` is the perfectness input from Kneser–Tits used in
Kaletha's proof of Proposition 2.4.2, in the quasi-split case. The
character-theoretic input `LCASeparation` is the point-separation part of
Pontryagin duality for locally compact Hausdorff abelian groups in the
universe of $X$. `CircleSeparates K` is required also in the universe of
the kernel. The statement includes its direct verification for every
Pontryagin dual of a discrete abelian group, covering both compact kernels.
