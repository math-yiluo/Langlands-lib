# Shifts into absolute convergence for arbitrary parabolics

Write $D$ for the interior of the set of parameters at which the scalar weight of `ArchimedeanIntegral` is integrable. The sets `WeylLift.shiftedRegion` are

$$
D_j=\{\nu\mid \nu+4j\rho_P\in D\},\qquad j\in\mathbb N .
$$

For a Borel measure on the quotient they are open and convex. Under `MeasureLaw`, finiteness on compact sets and `HasOppositeRepresentatives`, they are increasing and cover the full complex split dual. In particular every parameter has a neighborhood carried into the region of holomorphy of `ArchimedeanWeylHolomorphic` by a single shift.

The choice `determinantShift` comes from the determinant construction for the intertwining operator in Wallach, *Real Reductive Groups II* (1992), §10.2.1, printed p. 17. The exponent $4j\rho_P$ occurs on the space of translates of the $2j$-th power of the nilradical determinant coefficient, as in `isRightCovariant_of_mem_nilradicalCoeffSpace` in `MinimalPrincipalSeriesShiftProof`. The results here establish the domain properties needed for this shift. A functional equation relating the shifted and unshifted operators would be a further result.

## Strict positivity without minimality

`rho_pos_of_positiveRoot` extends the positivity used in `MinimalPrincipalSeriesShiftProof` to every parabolic pair. We give a direct argument using the Levi trace formula from `ParabolicNilradicalTrace`. For a positive root $\alpha$ pick a nonzero $X\in\mathfrak g_\alpha$ and put $Z=[X,X^\dagger]$. This is in the Levi algebra. With $B$ the regular trace pairing and $c=B(X,X^\dagger)>0$, we have $B(Z,T)=c\alpha(T)$ on the split part. Thus the trace dual of $\alpha$ is the orthogonal split projection of $Z$ divided by $c$.

Let $A=\operatorname{ad}X$ on the ambient algebra with inner product given by the involution trace form. Then $A^*=\operatorname{ad}(X^\dagger)$. The nilradical $W$ is invariant under $A$ and $[A,A^*]=\operatorname{ad}Z$. It is not invariant under $A^*$, since $A^*X=-Z$ pairs nontrivially with the regular element and $W$ pairs trivially with it.

In this situation `trace_commutator_pos` shows that the trace of $[A,A^*]$ on $W$ is positive. Indeed for $B_0=A|_W$ and $L=A^*|_W-B_0^*$, viewing both terms as maps to the ambient space, the trace equals

$$
\operatorname{tr}(B_0B_0^*)-\operatorname{tr}(B_0^*B_0)+\sum_i\|Le_i\|^2
$$

for any orthonormal basis $(e_i)$ of $W$. The first two terms cancel and $L$ is nonzero. By `leviNilradicalTrace_eq` the trace is twice $\rho_P$ of the split projection of $Z$. This proves the desired positivity.

## Exhaustion

For each positive root, strict positivity implies that the real part of the shifted parameter on its trace dual eventually exceeds any fixed threshold. There are only finitely many positive roots. Consequently the shifts eventually enter the translated cone in `exists_integrable_weight`, which is open.

The scalar weight at a fixed quotient point is an exponential of a real affine function. Convexity of the exponential bounds the weight on a segment by the corresponding convex combination of the two endpoint weights. It follows that the integrability domain, its interior and all its translates are convex. If $\nu\in D_i$ and $i\le j$, choose $k>j$ with $\nu\in D_k$. Interpolating the shifts at $i$ and $k$ gives $\nu\in D_j$.
