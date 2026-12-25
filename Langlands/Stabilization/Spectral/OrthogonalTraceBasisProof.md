# Proof of the orthogonal basis comparison

`orthogonal_change` proves `OrthogonalStatement` of the module
`Langlands.Stabilization.Spectral.OrthogonalTraceBasis`. The fixed-label
part formalizes the elementary change of basis on printed p. 1211 of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.4 (`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
There a finiteness property of the orthogonal basis of simple elliptic
representations passes to every other orthogonal basis, and the central
character is the same for both bases. The orbit part proves the uniform
criterion described in `OrthogonalTraceBasis.md`. Its argument is
elementary linear algebra and is not taken from the source.

Throughout, $\langle\cdot,\cdot\rangle$ is conjugate-linear in the first
argument, as in Mathlib, and $L_f(P_i)$ is `tests L P i f`. Write
$P^*_i(x)$ for the $i$-th coordinate `P.repr x i` of a vector $x$ in the
basis $P$, and similarly $Q^*_j(x)$.

## Coordinate comparison

The column of `coordinates P Q` at $i$ is the coordinate vector of $P_i$
in $Q$. Expanding $P_i=\sum_j Q^*_j(P_i)\,Q_j$, a finite sum, and applying
the linear functional $L_f$ gives the trace identity of `Represents`. This
is `represents_coordinates`. It uses neither orthogonality hypothesis.

## Orthogonality and supports

For an orthogonal basis $P$ and a vector $x$, expanding $x$ in $P$ gives
$\langle P_i,x\rangle = P^*_i(x)\,\langle P_i,P_i\rangle$. The second factor
is nonzero because $P_i\neq 0$. Hence the $i$-th coordinate of $x$ is
nonzero exactly when $\langle P_i,x\rangle\neq 0$. With conjugate symmetry
this shows that the coordinate of $P_i$ along $Q_j$ is nonzero if and only
if $\langle P_i,Q_j\rangle\neq0$, if and only if the coordinate of $Q_j$
along $P_i$ is nonzero. The two coordinate changes have transposed supports.

## Visible neighbours

Let $Q_j$ be visible at type $t$, witnessed by a test $f$ of type $t$ with
$L_f(Q_j)\neq0$. Expand $Q_j$ in $P$ and apply $L_f$ by
`represents_coordinates` with the bases exchanged. Some term of this finite
sum is nonzero. Its index $i$ has $L_f(P_i)\neq0$, so $P_i$ is visible at
$t$, and its coordinate is nonzero, so $\langle P_i,Q_j\rangle\neq0$.

## Fixed type and label

Let the labels $p,q$ satisfy $p_i=q_j$ whenever
$\langle P_i,Q_j\rangle\neq0$, and fix a type $t$ and a label $\mu$.
A visible $Q_j$ with $q_j=\mu$ has a visible neighbour $P_i$, and then
$p_i=q_j=\mu$. Moreover $j$ lies in the finite support of the coordinate
vector of $P_i$ in $Q$, by the orthogonality of $Q$. So the visible indices
of $Q$ with label $\mu$ lie in a finite union over the visible indices of
$P$ with label $\mu$, which form a finite set by assumption. The converse
applies the same argument with $P$ and $Q$ exchanged. The label hypothesis
is read through conjugate symmetry.

## Twist orbits

The blocks are the maps sending an index to its orbit under $\Gamma$.

*Finite sources.* Fix an output block value $d$. If $d$ is the orbit of
no index, nothing contributes. Otherwise $d$ is the orbit of some $k$. Suppose the
coordinate of $P_i$ along $Q_j$ is nonzero with $j$ in this orbit. Then
$\langle P_i,Q_j\rangle\neq0$. Choose $\gamma$ with $\gamma j=k$. The twist
hypothesis gives $\langle P_{\gamma i},Q_k\rangle\neq0$. Thus $\gamma i$
lies in the finite support of the coordinate vector of $Q_k$ in $P$, and
$\gamma i$ has the orbit of $i$. The contributing input orbits therefore
form the image of a finite set. The inverse change
`(coordinates P Q).symm` is the change from $Q$ to $P$. The same argument
applies to it with the bases exchanged, using the twist hypothesis through
conjugate symmetry.

*Visible orbits of the second basis.* Fix $t$. Each visible $Q_j$ has a
visible neighbour $P_i$. The coordinate of $Q_j$ along $P_i$ is nonzero,
so the orbit of $j$ is a source of the orbit of $i$ for the change from
$Q$ to $P$. By assumption only finitely many orbits of visible $P_i$ occur.
Each of them has finitely many sources by the previous step, so the
visible orbits of $Q$ form a finite set.

*Blocks.* The finiteness clause of `Blocks` is the assumption for $P$
and the previous step for $Q$. To detect the orbit of $i$, take the
one-element set consisting of a type at which every $\gamma i$ is visible.
A block value that is the orbit of no index is detected by the empty set.
