# Inverse twisted conjugation on a radical quotient

`twistedRadicalQuotient` proves `TwistedRadicalQuotientStatement`. Fix two
parabolic charts $P,Q$ over a nonarchimedean local field $F$ of characteristic
zero, with equal embedded Levi morphisms and equal twisted Levi embeddings.
Write $U_P,U_Q$ for the radical groups on rational points and
$H=U_P\cap U_Q$ inside $U_Q$. Fix a twisted Levi coordinate $m$ and abbreviate
the chart roots by $r_P,r_Q$. For any compatible measure $\nu$ supplied by
`RadicalMeasure` and any $u\in U_Q$, the map
\[
 b(Hw)=H(a_m^{-1}(w)u)
\]
is a measurable equivalence of $H\backslash U_Q$ and satisfies
$b_*\nu=(r_Q/r_P)\nu$. Here $a_m$ is the forward twisted adjoint action.

## The two kernels of the Killing pairing

Work in the ambient Lie algebra $\mathfrak g$. The rational Levi cocharacter
of each chart gives an integral grading by `leviCocharacterLieWeights`.
Equality of the embedded Levi morphisms identifies the degree-zero spaces
with a single subspace $\mathfrak m$. Write $U,V$ for the positive parts,
the images of the two radical Lie algebras in $\mathfrak g$.

For either grading, `of_grading` proves that the Killing annihilator of
its positive part $V$ is $\mathfrak m+V$. Invariance of the trace form makes
nonnegative weights orthogonal to positive weights, since their sum is
nonzero in $F$. To prove the reverse inclusion, decompose a vector into its
nonnegative and negative parts. If it annihilates $V$, its negative part
also annihilates $V$ and hence vanishes by
`Weighted.LeviKillingPairing.eq_zero_of_killing_orthogonal` applied to the
reversed grading. This uses the centrality of the Killing radical for the
connected reductive ambient group.

It follows that the left kernel of the pairing on $U\times V$ is
$S=U\cap(\mathfrak m+V)$. To identify $S$, let $D$ be the adjoint operator
of the grading element for $U$. This element belongs to $\mathfrak m$.
Thus $D$ preserves both positive parts, kills $\mathfrak m$, and sends
$S$ into $U\cap V$. Its kernel on $\mathfrak g$ is $\mathfrak m$, disjoint
from $U$. The restriction to $S$ is therefore an injective endomorphism of
a finite-dimensional space and is surjective. Consequently $S=U\cap V$.
Exchanging the gradings and using symmetry proves the same description of
the right kernel. This is the argument of `paired_kernel`.

## The determinant identity

Form the scheme-theoretic intersection $C$ of the radicals by pullback.
The two projections inject $\operatorname{Lie}(C)$ into the radical Lie
algebras. Their images are exactly the two kernels above, since a pair of
tangent vectors with equal ambient image lifts to the pullback
(`tangent_projections`). Equality of the twisted embeddings makes the two
radical actions restrictions of the same ambient automorphism, so they
induce an automorphism of $C$ by `intersection_action`.

Let $A,B,T$ denote the differentials of these three actions on the first
radical, the second radical and the intersection. The ambient differential
preserves the Killing form. For the resulting invariant pairing let
$W\subseteq V^*$ be the image of $U\to V^*$. In `paired_det` the two exact
sequences are
\[
 0\to\operatorname{Lie}(C)\to U\to W\to 0,\qquad
 0\to\operatorname{Lie}(C)\to V\to W^*\to 0.
\]
The second surjection is evaluation. The action on $W$ is the restriction
of $(B^{-1})^*$, and that on $W^*$ is the dual of its inverse. Their
determinants cancel. Both kernel actions are $T$, so `intersection_det` gives
\[
 \det A\,\det B=(\det T)^2.
\]
The exact-sequence and differential calculations adapt those in
`Langlands.Endoscopy.SimultaneousTransfer.LeviDiscriminant`.

## Haar characters and the quotient

Use the convention $a_*\mu=\delta(a)^{-1}\mu$ for Haar measure $\mu$.
The closed embedding of $C$ identifies $C(F)$ with $H$ as a topological
group by `intersection_points`. As a closed subgroup of the first radical,
$C$ is unipotent. In `unipotent_haar`, the exponential coordinates of
`Unipotent.exists_expCoordinates` transport its action to a linear map
conjugate to $T$. The filtration in these coordinates gives the hypotheses
of `ParabolicChart.map_of_filtered`, so the forward Haar character on $H$
is $|\det T|_F$ for the residue-normalized absolute value. By `leviJacobian`,
$|\det A|_F=r_P^2$ and $|\det B|_F=r_Q^2$. Taking nonnegative square roots
in the determinant identity gives $\delta_H(a_m|_H)=r_P r_Q$.

The chart modulus gives $\delta_{U_Q}(a_m)=r_Q^2$. The common twisted
embedding ensures $a_m$ carries $H$ onto itself. In `inverse_quotient`,
`IsCompatible.map_quotientAutomorphism` applied to $a_m^{-1}$ gives the
pushforward factor
\[
 \frac{\delta_H((a_m|_H)^{-1})}{\delta_{U_Q}(a_m^{-1})}
 =\frac{r_Q^2}{r_P r_Q}=\frac{r_Q}{r_P}.
\]
Finally, compose the induced quotient homeomorphism with right translation
by $u$. Compatibility gives right invariance of $\nu$, so the factor is
unchanged. The underlying measurable equivalence is $b$.
