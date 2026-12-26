# Construction of the regular block weight

The theorem `regularWeight` proves `RegularWeightStatement` for the
ordered half-shift products of Waldspurger, *La formule des traces locale
tordue*, §2.7 (the construction used by Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. I, V.1.2). The proof
applies `banachWeight` (the theorem proving `BanachWeightStatement`) to the
operator-valued chamber family on the given root set \(R\) and Levi space
\(a\). The Banach space is \(\operatorname{End}(H)\) with the operator
norm, which is complete because \(H\) is finite dimensional.

Write \(D_S(\Lambda)=J'_S(\Lambda)J_S(\Lambda)\) (`RegularWeight.product`)
and
\[
 M_S(\Lambda)=D_S(0)\,D_S(\Lambda/2)^{-1}\,J_S(0)^{-1}J_S(\Lambda)
\]
(`RegularWeight.chamber`). Here \(D_S(\Lambda/2)^{-1}\) is the totalized
ring inverse `Ring.inverse`, which is zero at a non-unit, and
\(J_S(0)^{-1}\) is the inverse of the invertible map \(J_S(0)\). The
proof establishes the six conclusions of the statement in the following
way.

## Smoothness

Composition \((f,g)\mapsto f\circ g\) of complex linear maps is a bounded
bilinear map over \(\mathbb R\), obtained from `ContinuousLinearMap.compL`
by restriction of scalars. Hence, at every \(\Lambda\) near zero where
\(J_S\) and \(J'_S\) are smooth (the hypothesis `RegularData.smooth`),
\(D_S\) is smooth. The value \(D_S(0)\) is a unit (`RegularData.base`); by
continuity of \(D_S\) at zero and openness of the units of the Banach
algebra, \(D_S(\Lambda)\) is a unit for \(\Lambda\) near zero. Pulling
these two properties back along the continuous map
\(\Lambda\mapsto\Lambda/2\), which fixes zero, shows that for \(\Lambda\)
near zero, \(D_S\) is smooth at \(\Lambda/2\) and \(D_S(\Lambda/2)\) is a
unit. Inversion is smooth at units (`contDiffAt_ringInverse`), so
\(\Lambda\mapsto D_S(\Lambda/2)^{-1}\) is smooth at \(\Lambda\). The
factor \(D_S(0)\) is constant and \(J_S(0)^{-1}J_S(\Lambda)\) is the
composite of a constant with a smooth family, so \(M_S\) is smooth at
\(\Lambda\). Since there are finitely many chambers, one neighborhood of
zero serves for all of them.

At zero, \(D_S(0)D_S(0)^{-1}=1\) because \(D_S(0)\) is a unit, and
\(J_S(0)^{-1}J_S(0)=1\) because \(J_S(0)\) is invertible; thus
\(M_S(0)=1\).

## Ordered cancellations along walls

Let \(N\) be the neighborhood of zero given by `RegularData.walls`, and
take \(\Lambda\) with \(\Lambda\in N\) and \(\Lambda/2\in N\), which holds
near zero. Let \(S,T\) be adjacent along \(v\), with fixed invertible
\(A:K_S\to K_T\) and unit \(C\) on \(H\), and suppose \(\Lambda(v)=0\).
Then also \((\Lambda/2)(v)=0\) and \(0(v)=0\), so the transition formulas
apply at the three points \(0,\Lambda/2,\Lambda\):
\[
 J_T(0)=AJ_S(0),\quad J_T(\Lambda)=AJ_S(\Lambda),\quad
 D_T(0)=D_S(0)C,\quad D_T(\Lambda/2)=D_S(\Lambda/2)C.
\]
Since \(C\) is a unit, the totalized inverse satisfies
\((D_S(\Lambda/2)C)^{-1}=C^{-1}D_S(\Lambda/2)^{-1}\), whether or not
\(D_S(\Lambda/2)\) is invertible; and \((AJ_S(0))^{-1}=J_S(0)^{-1}A^{-1}\).
Therefore
\[
 M_T(\Lambda)=D_S(0)\,C\,C^{-1}\,D_S(\Lambda/2)^{-1}\,
 J_S(0)^{-1}A^{-1}\,A\,J_S(\Lambda)=M_S(\Lambda).
\]
The factor \(C\) enters on the right of \(D_S\) and its inverse on the
left of \(D_S(\Lambda/2)^{-1}\), so \(C\,C^{-1}\) are adjacent; likewise
\(A^{-1}A\). The cancellation uses only the order of the factors and never
moves \(C\) or \(A\) past a chamber operator. Together with smoothness this
shows that the family \(M\) is a `SmoothGerm`.

## The norm limit

Applied to the `SmoothGerm` \(M\), `banachWeight` gives a smooth
\(F:a^*\to\operatorname{End}(H)\) that agrees with
\(\sum_S\theta_S(\Lambda)^{-1}M_S(\Lambda)\) (`weightedSum`) on the set
`regular` of points where no \(\theta_S\) vanishes, near zero, and such
that this sum tends to \(F(0)\) in operator norm along `regular`. The set
`regular` is dense (`dense_theta_domain`), so the filter of its points
near zero is nontrivial. In a Hausdorff space the limit along a
nontrivial filter is unique, so `RegularWeight.weight`, defined as
`limUnder` of the sum along that filter, equals \(F(0)\). This gives both
the smooth extension with value \(W\) at zero and the convergence of the
sum to \(W\).

## The trace identity

Fix \(U\in\operatorname{End}(H)\). The map \(T\mapsto\operatorname{tr}(TU)\)
(`weightedBlock T U`) is complex linear; it is continuous because
\(\operatorname{End}(H)\) is finite dimensional. The scalar conclusion of
`banachWeight` for this functional says that the chamber functions
\(\operatorname{tr}(M_S(\Lambda)U)\) have weight \(\operatorname{tr}(F(0)U)\)
in the sense of `HasWeight`, and \(F(0)=W\).

## Equivariance

Suppose that near zero \(J_S(\Lambda)B=B'_SJ_S(\Lambda)\) and
\(J'_S(\Lambda)B'_S=BJ'_S(\Lambda)\) for every chamber. Then
\[
 D_S(t)B=J'_S(t)B'_SJ_S(t)=BD_S(t)
\]
for \(t\) near zero, in particular at \(t=0\) and, by pulling back along
halving, at \(t=\Lambda/2\). An element commuting with \(B\) has a ring
inverse commuting with \(B\): for a unit this is the inverse of a unit,
and otherwise the inverse is zero. Next,
\(J_S(0)^{-1}J_S(\Lambda)B=BJ_S(0)^{-1}J_S(\Lambda)\): applying the
invertible \(J_S(0)\), this is
\(J_S(\Lambda)B=J_S(0)BJ_S(0)^{-1}J_S(\Lambda)\), and the right side
equals \(B'_SJ_S(0)J_S(0)^{-1}J_S(\Lambda)=B'_SJ_S(\Lambda)\) by the
intertwining relation at \(0\). So every \(M_S(\Lambda)\), every term
\(\theta_S(\Lambda)^{-1}M_S(\Lambda)\) and the whole sum commute with
\(B\) near zero. The commutant \(\{T: TB=BT\}\) is closed, and the
filter is nontrivial, so it contains the norm limit \(W\).
