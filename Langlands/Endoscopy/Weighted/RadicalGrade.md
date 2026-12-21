# The finite average and the radical lattice volume

`RadicalGradeStatement` isolates the two calculations underlying (9) of
J.-L. Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §5.3, p. 1791, using the filtration in §4.1, p. 1776.
Only additive groups, finite reductions and an additive Haar measure are
needed for these calculations.

## Integrating an inflated test

Use $L,M,U$ for the additive groups of the ambient Lie algebra, Levi Lie
algebra and unipotent Lie algebra in the calculation. The maps $e:M\to L$
and $f:U\to L$ play the role of the inclusions. For the depth lattices
$T,P,S$ in the three groups assume
\[
 e(y)+f(n)\in T \iff y\in P\text{ and }n\in S.
\]
Take reductions $p:T\to A$, $q:P\to D$, $r:S\to B$ to finite additive
groups and maps $i:D\to A$, $j:B\to A$, all additive. Assume that $r$ is
surjective with compact open fibres in $U$ and that
$p(e(y)+f(n))=i(q(y))+j(r(n))$ on $P\times S$.

For a complex function $\psi$ on $A$, put
\[
 \psi_M(z)=|B|^{-1}\sum_{b\in B}\psi(i(z)+j(b)).
\]
This is the function denoted by $\psi_{Q'\cap L}$ in §5.3. Write $R$
and $R_M$ for inflation along $p$ and $q$, respectively, extended by zero
off the corresponding lattice. For every $y\in M$ the integrand below is
integrable for additive Haar measure $dN$ on $U$, and the stated identity is
\[
 \int_U R\psi(e(y)+f(n))\,dN(n)=\operatorname{vol}(S)R_M\psi_M(y).
\]
In particular the same finite operation on tests applies in any two
realizations with common grade maps $i,j$.

## Comparing the volume to depth zero

Suppose $S_0\supseteq\cdots\supseteq S_k$ are compact open subgroups of
$U$ with surjective additive maps $S_a\to B_a$ of kernel $S_{a+1}$ for
$0\leq a<k$, with $B_a$ finite. The second part states
\[
 \frac{\operatorname{vol}(S_0)}{\operatorname{vol}(S_k)}=c,\qquad
 \frac{\operatorname{vol}(S_k)}{\operatorname{vol}(S_0)}=c^{-1},\qquad
 c=\prod_{a=0}^{k-1}|B_a|.
\]
For depth $r\leq0$, take the jumps from $r$ to $0$, with the depth-$r$
lattice first. For $r\geq0$, start at depth zero and use the reciprocal
ratio. The volume relative to depth zero in (9) thus depends only on the
successive radical grade orders. The identification of the filtration
and its quotients in each field is separate from this measure calculation.

The last display on p. 1776 prints a sum. The formula here uses a product
because each $S_a$ is the disjoint union of $|B_a|$ translates of
$S_{a+1}$, each of the same measure. At $r=0$ the ratio is one, the empty
product. Grades of order one can be omitted.
