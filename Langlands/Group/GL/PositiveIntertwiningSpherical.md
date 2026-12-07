# Positive intertwining integrals of spherical functions: the Gindikin–Karpelevich form

This module evaluates the positive intertwining integral
\(I_w\Psi_\chi(y)=\int_{U_w}\Psi_\chi(w^{-1}ay)\,da\) of the module
`Langlands.Group.GL.PositiveIntertwiningIntegral` on the positive
spherical functions \(\Psi_\chi\) of
`Langlands.Group.GL.IwasawaSphericalFunction`, for a nonarchimedean local
field \(F\) and an element \(\pi\) of order one. It proves
\[
I_w\Psi_\chi=I_w\Psi_\chi(1)\cdot\Psi_{w\cdot\chi}
\]
and that \(I_w\Psi_\chi(1)\) is finite when every root inverted by
\(w\) has root value below one. This is the convergence half of the
Gindikin–Karpelevich computation for \(\mathrm{GL}_{m+1}\), reduced, as
in Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), §I.2, to simple reflections. The module does not compute the
value \(I_w\Psi_\chi(1)\); it only bounds it.

## Root values and the convergence condition

`rootValue F χ i j` is \(\chi(e_i-e_j)\,q^{j-i}\), where \(q\) is the
residue cardinality. If \(\chi=\delta^{1/2}\nu\) with the half modulus
\(\delta^{1/2}(\lambda)=\prod_{a<b}q^{(\lambda_b-\lambda_a)/2}\), then
\(\delta^{1/2}(e_i-e_j)=q^{i-j}\) and the root value is
\(\nu(e_i-e_j)\). `RootCondition F w χ` requires the root value to be
below one at every pair \(i<j\) with \(w(j)<w(i)\), the positive roots
made negative by \(w\). For an adjacent transposition \(s=s_k\)
(\(k'=k+1\)), `rootValue_weylAction_simpleReflection` shows that the
root values of \(s\cdot\chi\) are those of \(\chi\) permuted by \(s\);
`simpleReflection_val` is the arithmetic of \(s\) on indices that it
uses.

## Matrix identities for a simple reflection

- `lt_of_simpleReflection_lt`: \(s_k\) preserves the order of every
  pair \(i<j\) other than \((k,k')\).
- `permutation_inv_conj_mem_upperUnipotent_of_entry`: conjugating an
  upper unipotent matrix with vanishing \((k,k')\) entry by \(s_k\)
  gives an upper unipotent matrix.
- `transvection_conj_entry`: for \(u\) upper unipotent,
  \((1+cE_{kk'})\,u\,(1+(u_{kk'}+c)E_{kk'})^{-1}\) has vanishing
  \((k,k')\) entry.
- `torus_conj_transvection`: \(\pi^{-\lambda}(1+cE_{kk'})\pi^{\lambda}
  =1+\pi^{\lambda_{k'}-\lambda_k}c\,E_{kk'}\);
  `torus_inv_eq_torus_neg` and `permutation_inv_conj_torus`
  (\(w^{-1}\pi^\lambda w=\pi^{\lambda\circ w}\)) are the companion
  identities.
- `permutation_inv_mul_transvectionUnit`: for \(c\ne0\), the rank-one
  matrix factorization
  \[
  s_k^{-1}(1+cE_{kk'})=(1+c^{-1}E_{kk'})\;
  \mathrm{diag}(\dots,-c^{-1},c,\dots)\;(1+c^{-1}E_{k'k}),
  \]
  with \(-c^{-1}\) and \(c\) in positions \(k\) and \(k'\). It is an
  Iwasawa decomposition only when \(c^{-1}\in\mathcal O_F\): then the
  last factor lies in \(\mathrm{GL}_{m+1}(\mathcal O_F)\), and writing
  \(c=\varepsilon\pi^{-j}\) with \(\varepsilon\) a unit, the diagonal
  unit factors are absorbed into the compact factor, leaving the torus
  part \(\pi^{j(e_k-e_{k'})}\). For \(c=\pi\), for instance, the last
  factor \(1+\pi^{-1}E_{k'k}\) is not integral.
- `diagonalUnits_mem_maximalCompact`: a diagonal matrix of units lies
  in \(\mathrm{GL}_{m+1}(\mathcal O_F)\).

## The integral of a simple reflection

- `intertwining_mul_integral`: \(I_w\Phi\) is right
  \(\mathrm{GL}_{m+1}(\mathcal O_F)\)-invariant when \(\Phi\) is.
- `intertwining_simpleReflection_unipotent_mul`: for \(\Phi\) left
  invariant under the upper unipotent group, so is \(I_{s_k}\Phi\). By
  the identities above, \(s_k^{-1}(1+cE_{kk'})u\) equals an upper
  unipotent matrix times \(s_k^{-1}(1+(u_{kk'}+c)E_{kk'})\), and the
  shift \(c\mapsto u_{kk'}+c\) preserves \(\mu_F\).
- `lintegral_mul_left_scaling`: \(\int f(ac)\,d\mu_F(c)=|a|^{-1}\int
  f\,d\mu_F\), from the Library's `BaseChange.map_mul_residueAbsolute`;
  `residueAbsoluteNNReal_uniformizer` and its corollaries give
  \(|\pi|=q^{-1}\).
- `intertwining_simpleReflection_torus_mul`:
  \(I_{s_k}\Psi_\chi(\pi^\lambda y)=(s_k\cdot\chi)(\lambda)\,
  I_{s_k}\Psi_\chi(y)\). Moving \(\pi^\lambda\) to the left produces
  \(\chi(\lambda\circ s_k)\) and rescales \(c\) by
  \(\pi^{\lambda_{k'}-\lambda_k}\), which contributes
  \(q^{\lambda_{k'}-\lambda_k}\).
- `intertwining_simpleReflection_spherical`: hence, by the uniqueness
  result `eq_mul_spherical`,
  \(I_{s_k}\Psi_\chi=I_{s_k}\Psi_\chi(1)\cdot\Psi_{s_k\cdot\chi}\).
- `spherical_permutation_inv_mul_transvectionUnit`: if \(j\in\mathbb N\)
  and \(\pi^jc\) is a unit, then
  \(\Psi_\chi(s_k^{-1}(1+cE_{kk'}))=\chi(e_k-e_{k'})^j\). Since
  \(j\ge0\), \(c^{-1}\) is integral, so the rank-one factorization is an
  Iwasawa decomposition; the proof checks this integrality before using
  the right \(\mathrm{GL}_{m+1}(\mathcal O_F)\)-invariance of
  \(\Psi_\chi\).

## Finiteness for a simple reflection

`spherical_permutation_inv_mul_transvectionUnit_le` bounds
\(c\mapsto\Psi_\chi(s_k^{-1}(1+cE_{kk'}))\) by
\(\sum_{j\ge0}\chi(e_k-e_{k'})^j\,\mathbf 1[\pi^jc\in\mathcal O_F]\):
for integral \(c\) the value is \(1\), and otherwise \(c\) has valuation
\(-j<0\) and the value is \(\chi(e_k-e_{k'})^j\).
`intertwining_simpleReflection_lt_top` integrates this bound: the set
\(\{\pi^jc\in\mathcal O_F\}\) has measure \(q^j\mu_F(\mathcal O_F)\), so
the integral is at most
\(\sum_j(\chi(e_k-e_{k'})q)^j\mu_F(\mathcal O_F)=
(1-x)^{-1}\mu_F(\mathcal O_F)\) with \(x=\chi(e_k-e_{k'})q\), the root
value at \((k,k')\). It is finite when \(x<1\).

## General permutations

- `exists_descent`: a permutation other than the identity has an
  adjacent descent \(w(k+1)<w(k)\) (otherwise it is strictly monotone,
  hence the identity).
- `permutationInversionCount_descent`: for a descent,
  \(w=(ws_k)s_k\) is length-additive.
- `intertwining_spherical_of_descent`: for a descent,
  \(I_w\Psi_\chi(y)=I_{s_k}\Psi_\chi(1)\cdot
  I_{ws_k}\Psi_{s_k\cdot\chi}(y)\), from `intertwining_mul` and the
  simple-reflection formula.
- `intertwining_spherical`: by strong induction on the length,
  \(I_w\Psi_\chi(y)=I_w\Psi_\chi(1)\,\Psi_{w\cdot\chi}(y)\); the
  characters match by `weylAction_mul`.
- `intertwining_spherical_lt_top`: under `RootCondition F w χ`,
  \(I_w\Psi_\chi(y)<\infty\) for every \(y\). In the induction step the
  root \((k,k')\) gives finiteness of the simple factor, and the root
  condition for \(ws_k\) and \(s_k\cdot\chi\) follows from that for
  \(w\) and \(\chi\) because \(s_k\) permutes the remaining inverted
  roots and the root values (`rootValue_weylAction_simpleReflection`).

`exists_adjacent_descent` gives an adjacent descent for every nonidentity permutation of `Fin n`. The case `n = 0` is empty, and for `n = m + 1` this is `exists_descent`.
