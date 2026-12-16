# The scalar normalization of finite rank-two transfer

Let $F$ be a nonarchimedean local field of characteristic zero, let $n>0$ be even, and use the degree $n$ cover with determinant twist parameter zero. Write $i$ for the inclusion of the coefficient group and $P_n$ for `kpNthPowerLift`. For $a\in F^\times$, `kpFiniteScalarLift` is the element

$$
i\bigl(\operatorname{kpSignRootOfUnity}((-a^2,2a)_2)\bigr) P_n(aI).
$$

Here $(-a^2,2a)_2$ is the quadratic symbol `kpQuadraticEntrySign`. This definition extends the sign in `kpRankTwoTraceSign` using the trace and determinant of $aI$. It does not require evaluating a regular orbital integral at a singular matrix.

Suppose the cover has the topology of the given local splitting data. Let $f$ and $\varphi$ be Schwartz–Bruhat tests on the linear group and the cover, respectively. If `KPHeckeIntegralIdentity` holds at every $x$ for which $x^n$ is regular semisimple, with the twisted star image of $x$, then `kpFiniteScalarTransfer` gives

$$
f(aI)=|n|_F\,\varphi(\operatorname{kpFiniteScalarLift}(a))
$$

for every $a$, with the residue-normalized absolute value. The argument derives this consequence of regular matching from the affine power formula and regular orbital density.

Use the invariant coordinates $q=(t,t^2-\det x)$ with $t=\operatorname{tr}(x)/2$. At $(a,0)$ the slope of the affine power formula is $na^{n-1}$. Thus it remains nonzero nearby, and the ratio inside the absolute value in `kpRankTwoSlopeWeyl` specializes to $n^2$. Local constancy gives the Weyl factor ratio $|n|_F$ and a constant trace sign in a common neighborhood. For regular $x$ there, `RankTwoPower.weyl_eq` gives nonzero Weyl discriminant of $x^n$. The proof exhibits a Bézout identity for its quadratic characteristic polynomial and derivative to obtain regularity.

Take a compact clopen neighborhood $V$ of $(a,0)$ within this region. Pull back $\varphi$ along the power lift times the fixed sign and multiply by $|n|_F$. Cutting this function down to $q\in V$ gives a Schwartz–Bruhat test by continuity of the lift and the compact bound from `KPRankTwoAffineTransferProof`. On regular orbits there, the pointwise Weyl identity gives the same matching identity as for $f$. Cancel the positive linear Weyl factor to compare ordinary orbital integrals. The lemma `scalar_local` applies the same cutoff to $f$. Since $q$ is conjugation invariant, both orbital integrals vanish outside $V$ and remain unchanged inside it. Now `kpScalar_eq_of_orbitalEq` gives the equality at $aI$, where neither test was changed by the cutoff.
