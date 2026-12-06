# Lie-invariant subspaces of the Harris compact group

The Harris compact group \(K_c\) consists of the families \((g_i)_{i\in I}\) of
unitary \(n\times n\) matrices for which \(g_{d_0}\) commutes with the
signature matrix \(J=\mathrm{diag}(1,\dots,1,-1)\) of signature \((n-1,1)\).
It is a product of the connected groups \(U(n)\) and \(U(n-1)\times U(1)\).
For a connected compact group, a finite-dimensional subspace stable under the
complexified Lie algebra is stable under the group. This module proves that
statement for \(K_c\) directly from rank-one circle subgroups, without
topology on the group.

## Linear algebra

`blockSubmodule β b` is the subspace of vectors in \(\mathbb C^m\) supported
on the indices \(j\) with \(\beta(j)=b\), for a two-valued block predicate
\(\beta\).

`exists_block_eigenvector_ne_one`: let \(u\) be a matrix with
\(uu^*=1\) and \(u_{ab}=0\) whenever \(\beta(a)\ne\beta(b)\), and let
\(u\ne 1\). Then there are a vector \(v\) with \(v^*v=1\) supported in one
block, and a scalar \(z\) with \(|z|=1\) and \(z\ne1\), such that
\(uv=zv\). The proof takes a block \(B\) moved by \(u\). The space
\(R=(u-1)B\) is nonzero, contained in \(B\), and stable under \(u\). It meets
the fixed space of \(u\) only in \(0\): if \(w=(u-1)y\) and \(uw=w\), then
\(w^*w = (uy)^*w - y^*w = (uy)^*(uw) - y^*w = 0\) by unitarity. An eigenvector
of \(u\) on \(R\) then has eigenvalue different from \(1\). Unitarity gives it
absolute value one, and the eigenvector is normalized.

## Rank-one circles

For \(v\in\mathbb C^n\) with \(v^*v=1\), `rankOneCircle` is the homomorphism
\(z\mapsto 1+(z-1)vv^*\) from the unit circle to matrices. It is a
homomorphism because \(vv^*\) is idempotent, and
\((1+(z-1)vv^*)^* = 1+(z^{-1}-1)vv^*\), so its values are unitary
(`star_rankOneCircle`, `rankOneCircle_mul_star`). On vectors,
\(x\mapsto x+(z-1)(v^*x)\,v\) (`rankOneCircle_mulVec`).

`harrisSignatureBlock d i` is the block predicate of the signature at the
factor \(i\): an index \(a\) lies in the positive block if \(a<n-1\) when
\(i=d_0\), and always when \(i\ne d_0\).

`harrisUnitaryCompactRankOneCircle d i hv hb` places the rank-one circle of
a unit vector \(v\) supported in one signature block at the factor \(i\), with
the identity at the other factors, as a homomorphism from the unit circle to
\(K_c\). Such a \(vv^*\) commutes with the signature matrix, so the values are
unitary for the signature form and unitary in the ordinary sense.

`isHarrisUnitaryTangent_rankOneCircle`: along \(t\mapsto\gamma(e^{it})\) the
tangent at \(t=0\) is \(i\) times the family with \(vv^*\) at the factor
\(i\) and zero elsewhere.
`rankOne_mem_harrisUnitaryCompactLie`: that family lies in the complexified
compact Lie algebra, the families whose entry at \(d_0\) commutes with
\(J\).

## Invariance

`harrisUnitaryCompact_mapsTo_of_lie`: let \(I\) be finite, let \(\kappa\) be
a representation of \(K_c\) on a complex vector space \(V\), and let
\(\pi\) be a linear map from the Harris unitary Lie algebra to
\(\mathrm{End}(V)\). Assume that for every tangent curve \(\gamma\) of the
stabilizer pair with tangent \(X\), every \(v\in V\), and every linear form
\(\ell\), the function \(t\mapsto \ell(\kappa(\gamma(t))v)\) has derivative
\(\ell(\pi(X)v)\) at \(0\); this is the derivative clause of a
\((\mathfrak g,K)\)-module. Then every finite-dimensional subspace
\(S\subseteq V\) with \(\pi(X)S\subseteq S\) for all \(X\) in the
complexified compact Lie algebra satisfies \(\kappa(g)S\subseteq S\) for all
\(g\in K_c\).

Proof. For a rank-one circle \(\gamma\), the derivative hypothesis says that
\(\pi\) of the projection family is the normalized differential of
\(\kappa\circ\gamma\). That operator preserves \(S\), so
`HasCircleDifferential.mapsTo` shows that every \(\kappa(\gamma(z))\)
preserves \(S\). For general \(g\), the proof uses strong induction on
\(\dim\mathbb C^{I\times n}-\dim\operatorname{Fix}(g)\), where
\(\operatorname{Fix}(g)\) is the space of families \(x\) with
\(g_ix_i=x_i\) for all \(i\). If \(g\ne1\), some factor \(g_i\ne1\) is
unitary and block diagonal for the signature. The linear lemma gives a unit
block vector \(v\) with \(g_iv=zv\), \(|z|=1\), \(z\ne1\). Put
\(g'=\gamma_{i,v}(z)^{-1}g\). Every \(x\in\operatorname{Fix}(g)\) has
\(v^*x_i=0\), since \(\bar z\,v^*x_i=(g_iv)^*(g_ix_i)=v^*x_i\), so
\(x\in\operatorname{Fix}(g')\). The family with \(v\) at \(i\) lies in
\(\operatorname{Fix}(g')\) but not in \(\operatorname{Fix}(g)\). Hence
\(\operatorname{Fix}(g')\) is strictly larger, the induction hypothesis
applies to \(g'\), and \(g=\gamma_{i,v}(z)\,g'\) preserves \(S\).

`harrisUnitaryCompact_intertwines_of_lie`: let \(\kappa_1,\kappa_2\) be two
representations of \(K_c\) on \(V_1,V_2\) with linear maps \(\pi_1,\pi_2\)
satisfying the same derivative hypothesis, and let \(V_1\) be
finite-dimensional. Every linear map \(f:V_1\to V_2\) with
\(f\pi_1(X)=\pi_2(X)f\) for \(X\) in the complexified compact Lie algebra
satisfies \(f\kappa_1(g)=\kappa_2(g)f\) for all \(g\in K_c\). The proof
applies the invariance theorem to the graph of \(f\), a finite-dimensional
subspace of \(V_1\times V_2\) with the product representation.
