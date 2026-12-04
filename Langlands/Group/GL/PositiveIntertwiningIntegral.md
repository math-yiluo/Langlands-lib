# Positive intertwining integrals of spherical functions

This module sets up the standard intertwining integral on
\(\mathrm{GL}_{m+1}(F)\), for a nonarchimedean local field \(F\), as a
Lebesgue integral of nonnegative functions, together with the action of
permutations on positive characters of the exponent lattice that
describes its effect on the spherical functions \(\Psi_\chi\) of the
module `Langlands.Group.GL.IwasawaSphericalFunction`. These are the
positive majorant integrals of the classical convergence argument for
intertwining operators (D. A. Kazhdan and S. J. Patterson, *Metaplectic
forms*, Publ. Math. IHÉS 59 (1984), §I.2; the linear case goes back to
the Gindikin–Karpelevich computation).

## The Weyl action on exponent characters

`permuteExponent w` is the automorphism \(\lambda\mapsto\lambda\circ w\)
of \(\mathbb Z^{m+1}\). `residueUnit F` is the residue cardinality
\(q\) as a positive real unit. `inversionModulus F w` is the character
\[
\lambda\mapsto\prod_{(i,j)}q^{\lambda_j-\lambda_i},
\]
the product over the roots \((i,j)\) of
\(U_w=U\cap wU^-w^{-1}\) (`InversionRoot w`, module
`Langlands.Group.GL.InversionUnipotentHaar`), and
`weylAction F w χ` is
\[
(w\cdot\chi)(\lambda)=\chi(\lambda\circ w)\prod_{(i,j)}q^{\lambda_j-\lambda_i}.
\]
The correction factor is the modulus of the torus acting on \(U_w\):
conjugation by \(\varpi^\lambda\) scales the root coordinate \((i,j)\)
by \(\varpi^{\lambda_i-\lambda_j}\), whose absolute value is
\(q^{\lambda_j-\lambda_i}\). Writing the action this way, rather than as
the action \(\chi\mapsto w(\chi\delta^{-1/2})\delta^{1/2}\) on
normalized characters, avoids square roots of \(q\).

- `weylAction_one`: \(1\cdot\chi=\chi\) (the identity has no roots,
  `isEmpty_inversionRoot_one`).
- `weylAction_mul`: for a length-additive product,
  \((w_1w_2)\cdot\chi=w_1\cdot(w_2\cdot\chi)\). The modulus factor
  splits along the bijection `inversionRootSumEquiv` between the roots
  of \(w_1w_2\) and the roots of \(w_2\) (translated by \(w_1\))
  together with those of \(w_1\).

## The integral

For a function \(\Phi\) on \(\mathrm{GL}_{m+1}(F)\) with values in
`ℝ≥0∞` and an additive measure \(\mu_F\) on \(F\),
`intertwining μF w Φ y` is
\[
(I_w\Phi)(y)=\int_{U_w}\Phi(w^{-1}a\,y)\,da,
\]
the integral over the inversion coordinates of \(a\) for the product
measure \(\bigotimes\mu_F\). Here \(w^{-1}\) is the inverse of the
permutation matrix of \(w\).

- `continuous_intertwining_integrand` and `intertwining_const_mul`:
  the integrand is continuous for continuous \(\Phi\), and constants
  come out of the integral.
- `intertwining_mul`: for a length-additive product and a continuous
  \(\Phi\), \(I_{w_1w_2}\Phi=I_{w_1}(I_{w_2}\Phi)\). The proof
  substitutes \(a=w_1a_2w_1^{-1}a_1\) using
  `inversionProduct_measurePreserving`, applies Tonelli's theorem
  (`lintegral_prod_symm`) and checks
  \((w_1w_2)^{-1}w_1a_2w_1^{-1}a_1y=w_2^{-1}a_2\,(w_1^{-1}a_1y)\).
  No integrability hypothesis is needed because the integrands are
  nonnegative.
- `intertwining_one`: \(I_1\Phi=\Phi\); the coordinate space of
  \(U_1=\{1\}\) is a point with the Dirac measure.

## Simple reflections

For \(k'=k+1\), the simple reflection `simpleReflection k k'` has the
single root \((k,k')\) (`isInversionRoot_simpleReflection_iff`,
`simpleRootUnique`), so its modulus factor is \(q^{\lambda_{k'}-\lambda_k}\)
(`inversionModulus_simpleReflection`). `transvectionUnit i j hij c` is
the elementary matrix \(1+cE_{ij}\) as an invertible matrix, with its
multiplication, inverse, membership in the upper unipotent group for
\(i<j\) and in \(\mathrm{GL}_{m+1}(\mathcal O_F)\) for integral \(c\).
Permutation matrices lie in \(\mathrm{GL}_{m+1}(\mathcal O_F)\)
(`permutation_mem_maximalCompact`). The coordinate matrix of
\(U_{s_k}\) is the elementary matrix
(`inversionCoordinates_symm_simpleReflection`), and
`intertwining_simpleReflection` writes \(I_{s_k}\Phi(y)\) as the
single additive integral
\(\int_F\Phi(s_k^{-1}(1+cE_{kk'})y)\,d\mu_F(c)\).
