# Transport of the weighted trace formula to rational quotient objects

`quotientTrace` proves [`QuotientTraceStatement`](QuotientTrace.md) by
transporting the formula of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 8.1.6, from geometric twists to fppf quotient objects.
The formula for geometric twists comes from [`schemeTrace`](SchemeTraceProof.md).

## Stabilizers and the quotient equivalence

Write \(G\) for the group and \(X\) for the scheme on which it acts.
In `compactStabilizers` the action graph \((g,x)\mapsto(gx,x)\) pulls
back the diagonal of \(X/k\) to the stabilizer inside \(G\times_k X\).
Separatedness makes this inclusion a closed immersion. Composing it with
\(G\times_k X\to X\), a base change of the quasi-compact map \(G\to\operatorname{Spec} k\),
gives a quasi-compact stabilizer projection. Base change to each geometric
point proves `HasQuasiCompactGeometricStabilizers`.

Applying [`quotientTwists`](QuotientTwistsProof.md) now gives an equivalence
\(e\) to `SchemeTwists`,
a geometric section \(s_A\) for every quotient object \(A\), smoothness of
the discrete Galois module and a class function \(\mathrm{cl}\). The sections
witness existence in `IsTorsorClass`. The comparison gives the required
cocycle and class equality for **every** choice of section. The scheme
trace formula gives finiteness of `SchemeTwists`, which
`IsFinite.of_equivalence` transfers to the quotient groupoid.

## Equality of weights

The geometric component group is finite by `GaloisPoint.pointComponents`
applied to the quasi-compact group, hence finitely generated. For a
character \(\kappa\) of continuous \(H^1\), [`pointCharacter`](PointCharacterProof.md)
gives a lift \(\chi\). Its Frobenius invariance lets us apply the scheme
trace formula to \(\chi\).

Let \(c\) denote the component projection and \(\sigma\) geometric
Frobenius. For each \(A\) take the continuous cocycle \(z\) attached to
the particular section \(s_A\) used by \(e\). It satisfies
\(z(g)g(s_A)=s_A\) for all Galois elements \(g\) and represents
\(\mathrm{cl}(A)\). Thus the twist \(p_A\) of \(e(A)\) equals
\(z(\sigma)\). The cocycle clause of `IsComponentLift` gives
\[
  \kappa(\mathrm{cl}(A))=\kappa([z])
    =\chi(c(z(\sigma)))=\chi(c(p_A)).
\]
This proves that `torsorWeight` is the pullback of `twistWeight`.
By `weightedCard_pullback` the two sums agree, including their
automorphism denominators. The factor \(|G^0(k)|\) and the Frobenius
operators on the \(\chi\circ c\) character spaces are unchanged, so the
scheme identity gives the claimed alternating trace.
