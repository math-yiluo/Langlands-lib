# Eligible compact-complement types from finite-dimensional representations

The module `HarrisKottwitzMatrixPacketBijection` compares the packet of the signature unitary
group with the packet of its distinguished factor. Its converse direction needs an *eligible
type* `IsHarrisMatrixEligibleType n d η ξ τ dτ`: a unitary irreducible matrix representation
\(\tau\) of the compact complement \(J\), with a differential \(d\tau\), that is compatible with
the central character \(\eta\) and with the infinitesimal character of \(\xi\). This module builds
such a type from any finite-dimensional representation of \(U\) that has the same central
character and the same place-wise infinitesimal characters. Kottwitz, *On the
\(\lambda\)-adic representations associated to some simple Shimura varieties*, p. 657, takes the
contragredient of the coefficient representation for this role.

Notation: \(U\) is `HarrisUnitaryGroup n I d`, the matrix model of
\(U(n-1,1)\times U(n)^{I\setminus\{d\}}\); \(J\) is `harrisMatrixCompactComplement n d`, the
kernel of the projection to the distinguished factor; \(L\) is `HarrisUnitaryLieAlgebra n I`,
the tuples of complex \(n\times n\) matrices; \(e\) is `harrisMatrixUnitaryProductEquiv n d`,
the splitting \(U_1\times J\cong U\). \(V\) is a complex vector space with a representation
\(\pi_V\colon U\to\operatorname{End}(V)\), a Lie action \(\xi\colon L\to\operatorname{End}(V)\)
and a character \(\eta\) of the centre of \(U\).

## Statement

`HarrisMatrixEligibleTypeExistenceStatement n d πV ξ η`, for finite `I` and
finite-dimensional `V`: if

1. \(V\neq 0\);
2. every matrix coefficient \(g\mapsto\ell(\pi_V(g)v)\) is continuous on \(U\);
3. for every curve \(\gamma\) in \(U\) tangent to \(X\in L\) (`IsHarrisUnitaryTangent`) and
   every \(v\), \(\ell\), the function \(t\mapsto\ell(\pi_V(\gamma(t))v)\) has derivative
   \(\ell(\xi(X)v)\) at \(0\);
4. every central \(z\) of \(U\) acts by \(\eta(z)\);
5. for every place \(i\neq d\) and every \(z\) in the centre of the enveloping algebra of
   \(\mathfrak{gl}_n(\mathbb C)\), the lift of \(\xi\circ\)`harrisMatrixPlaceLie n I i` maps
   \(z\) to a scalar,

then there are \(m\), \(\tau\colon J\to M_m(\mathbb C)\) and \(d\tau\colon L\to
M_m(\mathbb C)\) with `IsHarrisMatrixEligibleType n d η ξ τ dτ`. The theorem
`harrisMatrixEligibleTypeExistence_statement` proves it.

## Construction

Let \(W\subseteq V\) be a nonzero \(J\)-stable subspace of minimal dimension
(`exists_harrisMatrixMinimalComplementSubspace`), \(b\) a basis of \(W\) indexed by
`Fin m` with \(m=\dim W\), and \(r\colon V\to W\) a linear left inverse of the inclusion.
The restriction of \(\pi_V\) to \(J\) and \(W\) (`harrisMatrixRestrictHom`), read in the basis
\(b\), is \(\tau_0\colon J\to M_m(\mathbb C)\); its entries
\(\tau_0(c)_{pq}=(b^*_p\circ r)(\pi_V(c)b_q)\) are matrix coefficients of \(\pi_V\), so
\(\tau_0\) is continuous. As \(J\) is compact (`compactSpace_harrisMatrixCompactComplement`),
Weyl's unitarian trick `Langlands.CompactUnitary.exists_isUnit_conj_mem_unitaryGroup`
(Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., §5.1, p. 138) gives an invertible
\(B\) with every \(B\tau_0(c)B^{-1}\) unitary. Then
\(\tau(c)=B\tau_0(c)B^{-1}\) (`harrisMatrixConjAlgHom`) and
\(d\tau(X)=B\,[\xi(P_cX)|_W]_b\,B^{-1}\), where \(P_c\)
(`harrisMatrixComplementLieProjection`) sets the \(d\)-component to zero.

The conditions of `IsHarrisMatrixEligibleType` hold:

- \(m>0\) because \(W\neq 0\); continuity and unitarity as above.
- *Irreducibility.* A \(\tau\)-stable subspace \(W'\) of \(\mathbb C^m\) maps under
  \(x\mapsto b^{-1}(B^{-1}x)\in W\subseteq V\), an injective map intertwining \(\tau\) with
  \(\pi_V|_J\), onto a \(J\)-stable subspace of \(W\); by minimality it is \(0\) or \(W\), so
  \(W'\) is \(0\) or \(\mathbb C^m\). This is the argument of
  `Langlands.CompactUnitary.exists_irreducible_intertwiner`.
- *Stability of \(W\) under \(\xi(P_cX)\)* (`harrisMatrix_complementLie_stable`). For \(Y\) in
  the real form, the exponential curve of \(Y\) has \(J\)-component tangent to \(P_cY\)
  (`IsHarrisUnitaryTangent.harrisMatrixComplement`); for \(v\in W\) and \(\ell\) vanishing on
  \(W\), \(t\mapsto\ell(\pi_V(c_t)v)\) is zero, so \(\ell(\xi(P_cY)v)=0\), and \(W\) is the
  common kernel of such \(\ell\). A general \(X\) is \(Y+(-i)Z\) with \(Y,Z\) in the real form
  (`exists_harrisMatrixRealForm_decomposition`).
- *Derivative.* The entries of \(\tau_0\) along the \(J\)-component of a tangent curve are
  differentiated by hypothesis 3, and conjugation by \(B\) is a finite sum of products with
  constants.
- *Covariance.* Differentiating \(\pi_V(g\gamma(t)g^{-1})\) gives
  \(\pi_V(g)\xi(Y)=\xi(\mathrm{Ad}(g)Y)\pi_V(g)\) (`harrisMatrix_covariance`, using
  `IsHarrisUnitaryTangent.harrisMatrixConj`); with \(g=c_k\), the \(J\)-component of \(k\),
  \(\mathrm{Ad}(c_k)P_cX=P_c\mathrm{Ad}(k)X\) (`harrisMatrixComplement_adjoint`).
- *Central character.* A central \(c\in J\) acts on \(V\), hence on \(W\), by \(\eta(c)\), and
  conjugation fixes scalars.
- *Vanishing on the distinguished factor.* \(P_c\) kills the image of
  `harrisFactorLieInclusion n d` (`harrisMatrixComplementLieProjection_factor`).
- *Places \(i\neq d\).* \(P_c\) is the identity on place \(i\)
  (`harrisMatrixComplementLieProjection_place`), so \(d\tau\) at place \(i\) is an algebra
  homomorphism applied to the restriction of \(\xi\) at place \(i\) to \(W\). The enveloping
  lift commutes with algebra homomorphisms (`universalEnvelopingLift_algHom_comp`) and with
  restriction to a stable subspace (`lift_restrictLieAction_eq_smul`), so the scalar of
  hypothesis 5 is the common infinitesimal character.
