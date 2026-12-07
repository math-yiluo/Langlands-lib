# The sum-of-squares operator of the Harris norm-one group

The module `Langlands.Shimura.HarrisUnitaryCompactLaplacian` (file
`Langlands/Shimura/Unitary/HarrisUnitaryCompactLaplacian.lean`) concerns a representation
\(\pi\) of the Harris norm-one group \(G=\)`HarrisUnitaryGroup n I d` by bounded operators on a
complex normed space \(V\). It defines a Laplacian \(\Delta=\sum_k d\pi(X_k)^2\) on a subspace of
differentiable vectors and shows that \(\Delta\) commutes with the compact subgroup
\(K=\)`harrisUnitaryCompact n I d`. In the admissible case, admissibility then makes every
\(K\)-finite vector satisfy a monic polynomial equation in \(\Delta\).

## Conjugation

- `harrisArchimedeanInvolution_matrix`: for \(g\in G\), the involution \(\sigma\) maps the matrix
  of \(g\) to that of \(g^{-1}\). `star_harrisUnitaryMatrix_of_mem`: for \(g\in K\), the
  conjugate transpose is also the inverse.
- `harrisLieAdInv n I d g`: the action \(Y\mapsto g^{-1}Yg\) on the real Lie model
  \(\mathfrak s\). `harrisUnitaryExp_adInv`:
  \(\exp(g^{-1}Yg)=g^{-1}\exp(Y)g\).

## Orbit derivatives

- `harrisOrbitDerivative π Y w`: the Fréchet derivative at \(0\) of \(Z\mapsto\pi(\exp Z)w\) on
  \(\mathfrak s\), in the direction \(Y\). It is real linear in \(Y\)
  (`harrisOrbitDerivative_add_left`, `harrisOrbitDerivative_smul_left`). On vectors with
  differentiable orbit map at \(0\) it is additive and complex linear in \(w\)
  (`harrisOrbitDerivative_add`, `harrisOrbitDerivative_smul`,
  `harrisOrbitDerivative_real_smul`).
- `hasDerivAt_harrisOrbitDerivative`: for such \(w\) it is the derivative at \(0\) of
  \(t\mapsto\pi(\exp(tY))w\). `harrisOrbitDerivative_eq_of_hasDerivAt` identifies it with any
  such derivative.
- `differentiableAt_orbit_apply` and `harrisOrbitDerivative_apply` give the equivariance
  \(d\pi(Y)\,\pi(g)w=\pi(g)\,d\pi(g^{-1}Yg)\,w\). The proof writes
  \(\pi(\exp Z)\pi(g)w=\pi(g)\pi(\exp(g^{-1}Zg))w\) and uses the chain rule.

## The Laplacian

Fix a subspace \(W\) such that every \(w\in W\) has orbit map \(Z\mapsto\pi(\exp Z)w\)
differentiable at \(0\) (`hdiff`) and \(d\pi(Y)W\subseteq W\) for all \(Y\) (`hmem`).

- `harrisOrbitDerivativeEnd π W hdiff hmem Y`: \(d\pi(Y)\) as a linear operator on \(W\).
- `harrisCompactLaplacian π W hdiff hmem`: the operator
  \(\Delta=\sum_kd\pi(X_k)^2\) on \(W\), over the spanning family \(X_k=\)`harrisLieFrame n I d k`
  of `HarrisUnitaryFrobeniusFrame`. `coe_harrisCompactLaplacian_apply` unfolds it.
- `harrisCompactLaplacian_apply_compact`: if \(W\) is \(K\)-stable, then
  \(\Delta\,\pi(k)w=\pi(k)\,\Delta w\) for \(k\in K\). By equivariance,
  \(\Delta\pi(k)w=\pi(k)\sum_k\beta(k^{-1}X_kk,k^{-1}X_kk)\) for the real bilinear map
  \(\beta(Y,Z)=d\pi(Y)d\pi(Z)w\). Since \(k\) is unitary, `sum_harrisLieFrame_conj` replaces the
  conjugated frame by the frame.
- `exists_monic_aeval_harrisCompactLaplacian_eq_zero`: if moreover \(\pi\) is continuous and
  admissible for \(K\), every \(K\)-finite vector of \(W\) is annihilated by a monic polynomial in
  \(\Delta\). This is `exists_monic_aeval_eq_zero_of_isFiniteVector_submodule` applied to
  \(\Delta\).
