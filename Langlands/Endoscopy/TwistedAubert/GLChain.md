# The pinned action on the GL Aubert complex

`Langlands.Endoscopy.TwistedAubert.GLChainStatement` states transport on the
actual complex of smooth normalized induction–Jacquet terms. It includes the
geometric matching, the transport of normalized coefficients, the unsigned
squares and the signed action laws. The declarations in this module construct
maps and state targets. They do not prove the targets or use concentration of
cohomology.

## The index and the subgroups

Take a prime $p$, a `PadicField` $E$ over $\mathbf Q_p$ with its supplied
`TopologicalData` $D$, a field $F$ with an algebra structure on $E$, and a
continuous $F$-algebra automorphism $\sigma$ of $E$ with $\sigma^2=1$. This
includes the identity for $E=F$ and quadratic conjugation. For $G=\mathrm{GL}_n(E)$,
`glTwistContinuous` is the involution
\[
 \theta(g)=H\,{}^t(\sigma(g)^{-1})H^{-1},\qquad H_{i,n-1-i}=(-1)^i
\]
with all other entries zero. On the diagonal it reverses, conjugates and
inverts the entries. On the split diagonal the consecutive ratios therefore
transform by reversal. With zero-based indices $S=\mathrm{Fin}(n-1)$,
`roots n` sends $i$ to $n-2-i$. In the simple upper root subgroup the minus
from inversion cancels the ratio of adjacent antidiagonal signs. These
formulas motivate the index permutation. The Lean subgroup statement tests
it on the standard parabolics, Levis and radicals.

For the standard subset $J$ put $s=S\setminus J$. Write $a$ for the root
permutation and $as$ for `reflect s`. The cuts $s$ describe the block shape
`ActualCutComplex.shape s`, with a break after position $i$ for each $i\in s$.
Write $P_s,M_s,U_s$ for its upper parabolic, block diagonal Levi and upper
radical, so $P_s$ here is $P_J$ in AGIKMS. Reversal commutes with taking
complements. Inverse transpose followed by antidiagonal conjugation reverses
the order of the blocks and preserves upper block form. `Matches D θ` asks
that $\theta$ carry $P_{as},M_{as},U_{as}$ respectively onto $P_s,M_s,U_s$
and that $\delta_{P_s}^{1/2}(\theta b)=\delta_{P_{as}}^{1/2}(b)$. The modulus
comparison is natural because conjugations on the two radicals correspond
under a topological group isomorphism. Indexing by the target $s$ uses
$a^2=1$. The formulas include the empty root system for $n=1$ and also the
Library's rank-zero convention.

## Transport before inserting signs

Let $A$ be a smooth complex representation with action $\pi$ and let $T$ be
a complex linear equivalence of its space such that
$T\pi(g)v=\pi(\theta g)Tv$. The field, base field and representation universes
are independent. No finite length or irreducibility is required for these
maps. In the setting of Appendix B.4 take $T=\widetilde\pi(\theta)$. No
Whittaker normalization is selected here.

* `ambient` identifies the block Jacquet module with the trivial-character
  ambient quotient using `BlockShape.jacquetModuleEquiv` and
  `Jacquet.Localization.relations_one`. Between these identifications
  `coefficient` applies `Aubert.Twisted.jacquetMap`. The prescribed map is
  $q_s:[v]_{as}\mapsto[Tv]_s$.
* `inflated` pulls the normalized Jacquet action back along the Levi
  projection. `Compatible` asks $q_s$ to intertwine these actions at $b$ and
  $\theta b$. The Jacquet normalization is $\delta^{-1/2}$. After twisting
  by the positive half modulus `half`, the inducing action on a class is
  simply $[v]\mapsto[\pi(b)v]$ by `Transition.inducing_mk`. Thus the
  representative formula and the modulus equality explain the square.
* `change` puts these two compatibilities into `InductionTransport.Change`.
  Its `pullback` gives `unsigned`, a linear equivalence $u_s:X_{as}\to X_s$
  between `ActualCutComplex.Term` spaces, with
  $(u_sf)(g)=q_s(f(\theta^{-1}g))$. This is the argument $\theta g$ of
  Appendix B.4 since $\theta$ is involutive. Translation acts on the right.

For $s\subseteq t$ write $p_{s,t}$ for `Transition.quotient` and
$\phi_{s,t}$ for `ActualCutComplex.transition`. These project Jacquet classes
and apply that projection pointwise, respectively. `Squares` includes the
representative and function formulas above and requires
\[
 q_t p_{as,at}=p_{s,t}q_s,\qquad
 u_t\phi_{as,at}=\phi_{s,t}u_s.
\]
Both quotient paths send $[v]$ to $[Tv]$, explaining the second equality by
evaluation. `GLChainStatement` asserts `Matches` and `Compatible` as well as
the laws for all proofs of these conditions used to construct the maps.

## The signed action

The finite product `Degree k` realizes the direct sum over $|s|=k$, hence
corresponds to the source degree $|J|=r-k$, $r=|S|$. The differential raises
$k$. In decreasing wedge coordinates, right insertion of $e_i$ into the
wedge for $s\setminus\{i\}$ crosses exactly the smaller roots of $s$.
This gives `CutComplex.sign s i`. Let $\lambda_s$ be `orientationSign (roots n) s`,
the parity sign for the induced order change. `signedDegree` and its GL
specialization `signed` use
\[
 (L_k x)_s=\lambda_{as}\,u_s(x_{as}).
\]
The source orientation is essential even for a nonfixed pair of summands.
`AssemblyStatement` states for any cut diagram of this rank that the
unsigned transition squares imply commutation with `degreeDifferential`.
Indeed the scalar identity of `OrientationTransportStatement` exchanges
insertion of $i$ with insertion of $a(i)$, so reindexing the sum of arrows
accounts for the entire sign calculation.

`ActionLaws` states $L_k R(g)=R(\theta g)L_k$ and
$L_{k+1}d_k=d_k L_k$ for `ActualCutComplex.degreeRepresentation` and
`ActualCutComplex.differential`. The two substitutions and the two orientation
factors cancel under squaring. The target specifies that if $x_s(g)=[v]_s$
then $(L_k^2x)_s(g)=[T^2v]_s$, and requires $L_k^2=1$ when $T^2=1$.
The differential's own square is covered by `ActualCutComplex.differential_square`.

## Alternating trace

With the action of $g\rtimes\theta$ ordered as $R(g)L_k$, use the alternating
sum in cut degrees with factor $(-1)^k$. For a twisted test operator for
which the traces are defined, nonfixed summands are exchanged and have no
diagonal contribution. On a stable set $s$ the weight relative to unsigned
transport is `traceWeight`, namely $(-1)^{|s|}\lambda_s$. Each two-cycle
contributes one minus to the determinant. Thus the weight is
$(-1)^{\#(s/\langle a\rangle)}$. `ReversalSignsStatement` counts each orbit
by its least element. In $\mathrm{GL}_3$ at $J=\varnothing$ the two cuts
are swapped. The unique inversion gives $\lambda_s=-1$ and the degree is
two, so the weight is $-1$.

On the real split-center quotient, the logarithms of consecutive block ratios
give coordinates indexed by the breaks. The involution permutes them by
reversal, so the fixed dimension is the orbit count. This explains the
parabolic weight in AGIKMS Proposition B.5.1. Passing from the alternating
sum to a terminal object in source block $t$ introduces the additional
factor $(-1)^{r-t}$ there. Only the combinatorial weight is stated here.
The module makes no assertion of trace existence, a character identity or
a terminal-object comparison.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`,
`Atobe-Gan-Ichino-Kaletha-Minguez-Shin--Local intertwining relations and co-tempered A-packets--2024.pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
See §§1.3–1.4 p. 18 for normalization and the pinned twist, B.1 pp. 156–157
for the projections and determinant line, B.4 pp. 161–162 for the chain
action, and B.5 pp. 163–164 for the twisted trace convention. The extension
to arbitrary smooth coefficients and the formula for non-involutive $T$
come from the quotient and substitution calculations above.
