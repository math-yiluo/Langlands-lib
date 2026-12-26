# Proof: realizing the moving chart by a Levi orbit and a compact average

`Langlands.Endoscopy.Weighted.Unramified.raoRealization` proves
[`RaoRealizationStatement`](RaoRealization.md). The theorem
`RaoRealization.of_statements` derives the statement from
[`RaoCovarianceStatement`](RaoCovariance.md) and
[`RaoOrbitStatement`](RaoOrbit.md), and `raoRealization` applies it to their
proofs `raoCovariance` ([`RaoCovarianceProof`](RaoCovarianceProof.md)) and
`raoOrbit` ([`RaoOrbitProof`](RaoOrbitProof.md)). Notation is that of the
statement page: $i:M\to G$ and $j_M:Y\to X$ are the inclusions of the
[parabolic chart](../SimultaneousTransfer/ParabolicIntegral.md) `D.P`, $N$ is
its radical `D.P.U`, $K$ its compact subgroup `D.P.K`, and $G_0$ the rational
points of the unipotent data $U$.

## Measurable structures

The field $F$ carries its Borel σ-algebra, as in the statement, and is second
countable by
[`GeneralLocalField.secondCountableTopology`](../../HarmonicAnalysis/GeneralScalarHaarScalingProof.md), so the additive
parameter space $F^\alpha$ is a Borel space. The Levi twisted space $Y$, which
has no σ-algebra in the statement, is given its Borel σ-algebra; it is only
used to apply the two cited statements. The subgroup $L$ is a compact space.

## The parameter is a closed embedding

* `RaoRealization.isClosedEmbedding_slice`: for a $T_1$ space $\beta$ and $b\in\beta$, the
  slice $a\mapsto(a,b)$ is a closed embedding, with closed range
  $\alpha\times\{b\}$.
* $j_M$ is a closed embedding. The field `D.P.product` says that
  $(y,n)\mapsto j_M(y)\,n$ is a closed embedding of $Y\times N$. The radical
  $N$ is Hausdorff as a subgroup of $G$, so the slice at $n=1$ is a closed
  embedding, and the composite is $j_M$ by `right_one`.
* $G_0$ is Hausdorff, since $j$ embeds it into the Hausdorff group $G$. The
  slice of the closed embedding `U.closed` at the identity of the radical
  shows that $x\mapsto U.\xi(x)$ is a closed embedding $F^\alpha\to G_0$.
* The right orbit map $g\mapsto o\,g$ is a homeomorphism $G\to X$: it is
  bijective, continuous and open because the ambient twisted space is
  topological (`D.P.ambient`). Hence $x\mapsto o\,j(U.\xi(x))$ is a closed
  embedding. By hypothesis it equals $j_M\circ\xi$, and
  `IsClosedEmbedding.of_comp_iff` cancels the closed embedding $j_M$: the
  parameter $\xi$ is a closed embedding. In particular it is measurable.

## The density and the compact average

`RaoCovarianceStatement`, applied to the topological Levi twisted space
(`D.P.levi`), the closed subgroup $Q$, the Haar measure `U.dx`, the open set
`U.O`, the polynomial `U.P`, the measurable map $\xi$ and the matrix criterion,
shows that $\nu=$ `U.ν` is σ-finite, finite on compact sets and nonzero, that
it is concentrated on `U.O`, and that $\xi_*\nu$ transforms under $Q$ by the
modular character. With the orbit hypothesis on `U.O`, $\xi(x)$ lies in the
orbit of $p$ for $\nu$-almost every $x$.

`RaoOrbitStatement`, applied to the point $p$ with full stabilizer
$A=C.\mathrm{centralizer}(p)$, the quotient measure `D.l` of the right
invariant Haar measure `D.dm`, the factorization $M=QL$, the Haar measure
$dl$, the measure $\nu$ and the closed embedding $\xi$, gives a measurable
$r:F^\alpha\to M$ and a real $c>0$ with $r(x)^{-1}p\,r(x)=\xi(x)$ for
$\nu$-almost every $x$, such that $(x,l)\mapsto A\,r(x)l$ carries
$\nu\otimes(c\,dl)$ to `D.l.ν`. This $c$ is the scale of the result: no
relation between the Haar measures $dl$ and `D.P.dk` is used. The measures
`ENNReal.ofReal c • dl` and `c.toNNReal • dl` agree by definition.

## The Levi average and the model

The `LeviAverage` for the new compact parameter $L\times K$ with measure
$(c\,dl)\otimes dk$ takes the subgroup $L$ with its compactness, the hypotheses
$i(L)\subseteq K$ and that $i(L)$ normalizes $N$, the finite measure $c\,dl$,
the two projections as `l` and `k` (their joint map is the identity, which
preserves $(c\,dl)\otimes dk$), the representatives $r$ with the measure
identity above, and the given measure preserving map $s$ to $N$.

The `RaoModel` takes the embedding $j$, the origin $o$, the base $j_M(p)$ and
the scalar $d$; the conditions on $j$, $o$, $s$, the shift, the character and
the test are hypotheses of the statement, and the second projection is
continuous. The remaining fields are proved as follows.

* `fixed`: an element $h\in H$ is $i(a)$ for $a=e^{-1}(h)\in A$ by `D.he`, and
  $i(a)^{-1}j_M(p)\,i(a)=j_M(a^{-1}pa)=j_M(p)$ by `ParabolicChart.conj_i`,
  since $A$ fixes $p$.
* `orbit`: for $\nu$-almost every $x$,
  $i(r(x))^{-1}j_M(p)\,i(r(x))=j_M(r(x)^{-1}p\,r(x))=j_M(\xi(x))=o\,j(U.\xi(x))$.
* `commute`: the shifts $j(a(b))$ commute with all of $i(M)$, in particular
  with $i(r(x))$ for every $x$.

The required identities of the result, for $j$, $o$, $j_M(p)$, $d$, the two
projections, $s$, the measurability of $r$ and the almost everywhere identity
$r(x)^{-1}p\,r(x)=\xi(x)$, then hold by construction.
