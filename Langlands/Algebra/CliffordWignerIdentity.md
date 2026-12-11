# Cartan's formula and Wigner's homotopy for anticommutation relations

This module, namespace `Langlands.CliffordWigner`, proves the algebraic identities behind the
Cartan homotopy formula, Kuga's formula and Wigner's lemma of relative Lie algebra cohomology
in an abstract form. The operators live in an arbitrary complex algebra \(A\), not in the
endomorphisms of a cochain space, so that the identities apply equally to matrices whose
entries are operators.

## Sources

Borel and Wallach, *Continuous cohomology, discrete subgroups, and representations of
reductive groups*, 2nd ed. (2000): Theorem I.4.1 (the analogue of Wigner's result: the
relative Lie algebra cohomology vanishes when the Casimir-type operators of the two factors
differ) and Theorem II.2.5(iii) (Kuga's formula for the Laplacian). Vogan and Zuckerman,
*Unitary representations with non-zero cohomology*, Compositio Math. 53 (1984),
Proposition 5.4. The Library module `Langlands.Representation.Archimedean.WignerLemma` proves
Wigner's lemma by an explicit homotopy on alternating cochains; this module writes the same
homotopy in terms of exterior multiplication and contraction operators. Two of its lemmas,
`sum_bilinear_lie_eq_zero` and `sum_bilinear_eq_of_sum_tmul_eq`, are used here.

## Setting

\(A\) is a ring with a complex algebra structure. For a complex vector space \(M\),
`IsCAR ext con` says that linear maps \(\varepsilon\colon M^*\to A\) and
\(\iota\colon M\to A\) satisfy the canonical anticommutation relations
\[
\varepsilon(\varphi)\varepsilon(\psi)+\varepsilon(\psi)\varepsilon(\varphi)=0,\quad
\iota(x)\iota(y)+\iota(y)\iota(x)=0,\quad
\varepsilon(\varphi)\iota(x)+\iota(x)\varepsilon(\varphi)=\varphi(x)\cdot 1 .
\]
The model is exterior multiplication and contraction on \(\Lambda M^*\)
(`Langlands.CliffordWigner.isCAR_extMul_contr` in `DualExteriorCAR`). `IsCAR.map` transports
the relations along an algebra homomorphism \(A\to A'\). `CommutesCAR ext con a` says that
\(a\) commutes with every \(\varepsilon(\varphi)\) and every \(\iota(x)\).

From the section `Relations` on, \(M=L\) is a complex Lie algebra with a finite basis
\((e_j)\) and dual basis \((e^j)\) (`e.coord j`). The module defines

- `lam`: \(\lambda(x)=\sum_k\varepsilon(e^k)\,\iota([e_k,x])\);
- `dLam`: \(d_\Lambda=\tfrac12\sum_j\varepsilon(e^j)\lambda(e_j)\);
- `dOp α`: \(d_\alpha=\sum_j\alpha(e_j)\varepsilon(e^j)+d_\Lambda\) for a linear map
  \(\alpha\colon L\to A\);
- `hOp β a b`: \(H=\sum_l\beta(b_l)\iota(a_l)\) for a linear map \(\beta\colon L\to A\) and a
  finite family \((a_l,b_l)\) in \(L\times L\);
- `basicProj zs`: the ordered product \(\prod_{z\in zs}\iota(e_z)\varepsilon(e^z)\) over a
  list \(zs\) of indices.

On \(\Lambda L^*\), \(\lambda(x)\) is the derivation extending the coadjoint action and
\(d_\Lambda\) is the Chevalley–Eilenberg differential; with \(\alpha\) a representation,
\(d_\alpha\) is the Chevalley–Eilenberg differential with coefficients. These
interpretations are not used in this module: every statement is proved from the relations
alone.

## Relations

- `con_mul_lam_sub`: \(\iota(x)\lambda(y)-\lambda(y)\iota(x)=\iota([x,y])\). Each term
  \(\varepsilon(\varphi)\iota(z)\) has commutator \(\varphi(x)\iota(z)\) with \(\iota(x)\); the
  sum \(\sum_k e^k(x)\iota([e_k,y])\) is \(\iota([x,y])\) by expanding \(x\) in the basis.
- `lam_mul_ext_sub`: \(\lambda(x)\varepsilon(\varphi)-\varepsilon(\varphi)\lambda(x)=
  \varepsilon(-\varphi\circ\operatorname{ad}x)\), by the same computation with the roles of
  \(\varepsilon\) and \(\iota\) exchanged.
- `basicProj_mul_of_con_mul`: if \(\iota(e_z)Y=0\) for every \(z\in zs\), then
  \(\prod_{z\in zs}\iota(e_z)\varepsilon(e^z)\,Y=Y\). By induction on the list, using
  \(\iota(e_z)\varepsilon(e^z)=1-\varepsilon(e^z)\iota(e_z)\).
- `con_mul_dLam_add` (Cartan's formula for \(d_\Lambda\)):
  \(\iota(x)d_\Lambda+d_\Lambda\iota(x)=\lambda(x)\). The anticommutator of \(\iota(x)\) with
  \(\varepsilon(e^j)\lambda(e_j)\) is \(e^j(x)\lambda(e_j)+\varepsilon(e^j)\iota([e_j,x])\) by
  `con_mul_lam_sub`; summed over \(j\) each of the two parts gives \(\lambda(x)\), and the
  factor \(\tfrac12\) leaves \(\lambda(x)\). No Jacobi identity is needed.
- `con_mul_dOp_add` (Cartan's formula): if every \(\alpha(y)\) satisfies `CommutesCAR`, then
  \(\iota(x)d_\alpha+d_\alpha\iota(x)=\alpha(x)+\lambda(x)\).

## Wigner's identity

`dOp_mul_hOp_add`: let \(\alpha,\beta\colon L\to A\) be linear with values satisfying
`CommutesCAR`, with \(\alpha(x)\beta(y)-\beta(y)\alpha(x)=\beta([x,y])\), and let the tensor
\(\sum_l a_l\otimes b_l\in L\otimes L\) be \(L\)-invariant:
\(\sum_l([x,a_l]\otimes b_l+a_l\otimes[x,b_l])=0\) for all \(x\). Then
\[
d_\alpha H+Hd_\alpha=\sum_l\beta(b_l)\alpha(a_l).
\]
The anticommutator of \(d_\Lambda\) with \(\beta(b_l)\iota(a_l)\) is
\(\beta(b_l)\lambda(a_l)\) by `con_mul_dLam_add`. The anticommutator of
\(\alpha(e_j)\varepsilon(e^j)\) with \(\beta(b)\iota(a)\) is
\(\beta([e_j,b])\varepsilon(e^j)\iota(a)+e^j(a)\beta(b)\alpha(e_j)\) (`anticomm_term`). After
summation, the terms \(\beta(b_l)\varepsilon(e^k)\iota([e_k,a_l])\) coming from \(\lambda\) and
\(\beta([e_k,b_l])\varepsilon(e^k)\iota(a_l)\) cancel by the invariance of the tensor
(`sum_bilinear_lie_eq_zero` applied to a bilinear map), leaving
\(\sum_l\beta(b_l)\alpha(a_l)\).

`sum_sub_mul_add_eq` evaluates the right side in the case used for Kuga's formula: for
linear maps \(\pi,\tau\colon L\to A\) whose values commute with each other and a symmetric
tensor (\(\sum_l a_l\otimes b_l=\sum_l b_l\otimes a_l\)),
\(\sum_l(\pi-\tau)(b_l)(\pi+\tau)(a_l)=\sum_l(\pi(a_l)\pi(b_l)-\tau(a_l)\tau(b_l))\). With
\(\alpha=\pi+\tau\) and \(\beta=\pi-\tau\) for commuting Lie algebra homomorphisms, the
hypothesis \(\alpha(x)\beta(y)-\beta(y)\alpha(x)=\beta([x,y])\) holds, and Wigner's identity
becomes the difference of the two Casimir-type elements.

## Basis independence and naturality

- `sum_coord_eq_of_basis`: for a bilinear map \(G\) on \(L^*\times L\),
  \(\sum_jG(e^j,e_j)\) does not depend on the basis: expand \(e_j\) in the second basis
  \((f_i)\), exchange the sums, and use \(\sum_jf^i(e_j)e^j=f^i\). `lam_eq_of_basis` and
  `dLam_eq_of_basis` follow. `sum_coord_smul` and `sum_coord_smul_apply` record the expansion
  \(\sum_je^j(x)e_j=x\) and its image under a linear map.
- `coord_map`: the dual basis of the basis \((Be_j)\) is \((e^j\circ B^{-1})\).
- `mul_lam`, `mul_dLam`, `mul_dOp`: let \(B\) be a Lie algebra automorphism of \(L\) and
  \(U\in A\) with \(U\varepsilon(\varphi)=\varepsilon(\varphi\circ B^{-1})U\) and
  \(U\iota(x)=\iota(Bx)U\). Then \(U\lambda(x)=\lambda(Bx)U\), \(Ud_\Lambda=d_\Lambda U\),
  and \(Ud_\alpha=d_{\alpha'}U\) whenever \(U\alpha(x)=\alpha'(Bx)U\). Each is proved by
  computing the right side in the basis \((Be_j)\) and using basis independence.

## Twisted supertrace of an anticommutator

`supertrace_anticomm_eq`: let \(R\) be a ring, \(\sigma\colon R\to R\) a map with
\(\sigma\circ\sigma=\mathrm{id}\), \(\gamma\colon n\to R\), and \(a,b,\Theta\) square matrices
over \(R\) with \(\gamma_ia_{ij}=-a_{ij}\gamma_j\) (\(a\) is odd) and
\(a\Theta=\Theta\,\sigma(a)\) (\(\sigma\) applied entrywise). Then
\[
\sum_i\gamma_i\big((ab\Theta)_{ii}+(ba\Theta)_{ii}\big)
=-\sum_{i,j}\big(\sigma(\sigma(a_{ij}))\,y_{ji}-y_{ji}\,\sigma(a_{ij})\big),
\qquad y_{ji}=\gamma_j(b\Theta)_{ji},
\]
a sum of twisted commutators \(\sigma(x)y-yx\) with \(x=\sigma(a_{ij})\). The first sum is
rewritten with the oddness of \(a\), the second with \(a\Theta=\Theta\sigma(a)\) after
exchanging the summation indices. Nothing is assumed of \(\sigma\) beside
\(\sigma\circ\sigma=\mathrm{id}\); it need not be additive.
