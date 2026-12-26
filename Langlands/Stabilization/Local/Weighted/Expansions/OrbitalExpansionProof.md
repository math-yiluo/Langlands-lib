# Proof of the orbital tensor expansion from the corrected estimates

The theorem `orbitalExpansion` proves `OrbitalExpansionStatement` with its six
universe parameters `u v w z s y` in the order of the statement. The statement
is the existence part of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.3.2, assertion (ii) of the proposition on printed
p. 280. Its proof is on printed pp. 281–282, formulas (3)–(5).

## Normalization

The normalization is that of `OrbitalExpansionStatement`. All Haar measures are
fixed, so the space $D\otimes\mathrm{Mes}(M(F))^*$ of MW is the space
`geometricAt A p` with its basis $B$. For each Levi space $L$ the kernel
$\mathrm{Ann}^{L}_{\mathcal O}$ is `orbitalAnn p (r L)`, computed from the
restriction map $r_L$. Write $[\gamma]_L$ for the image of $\gamma$ in the
quotient, and put $n_L=\dim a-\dim L$. Every germ is taken at $1$ up to
almost everywhere equality (`germ`), and $\sim$ is the relation
`Equivalent S d` of II.3.1.

The coefficient `inverseRhoJ` is the map `rhoJ` of (5) multiplied by
$(-1)^{n_L}$. This is the sign $(-1)^{a_{\tilde M}-a_{\tilde L}}$ of the sum (3),
which MW leave outside definition (5). Accordingly `inverseClassSum` is
$(-1)^{n}$ times `classSum`. The weight $b_L(i)$ of a set of $n_L$ roots is the
signed covolume `basisWeight`, the factor $m(\underline\alpha,\gamma)\,
\mathrm{sgn}(\underline\alpha,\gamma)$ of p. 281, multiplied by $2^{-n_L}$.
These are the weights of `CoordinateExpansionStatement`.

## The implemented argument

**Membership.** A private lemma `classGerm_mem` proves that the germ of every
class sum lies in the corresponding space $U_J$. The function lies in
`representatives` by `classSum_mem`, and $U_J$ is the image of `representatives`
under `germ`. This provides the proof `hb` that the statement asks for first.

**Reduction to the basis.** Fix $\gamma$. Since $B$ spans `geometricAt A p`, the
proof inducts along `Submodule.span_induction`. This is the reduction by
linearity at the start of the existence proof on p. 281.

**A basis vector.** For $B_i$ put $k_L=w_L([B_i]_L)$ and take as representative
$$
g=\sum_{L\in\mathcal L(a)}\ \sum_{J\in\mathcal J_L}
  k_L\cdot\mathrm{inverseClassSum}(C_L,n_L,J,b_L(i)).
$$
Here $\mathcal J_L$ is `classes (C L) (n L)`.

*The estimate.* The theorem `correctionExpansion` takes $q_i$, $\chi$ and the
membership half of the coordinate hypothesis, the constants $k_L$, the
functions $f_K(B_i)$ and the row estimates `h i`. It gives
$$
f_a(B_i)\sim\sum_{L\in\mathcal L(a)}(-1)^{n_L}\,
  \mathrm{leviCorrection}(R,a,L,c_i(t))\,k_L .
$$
This is MW (3), obtained from the row estimates as on p. 281. By definition,
`leviCorrection R a L` is `familyZeroValue` for the roots $R_L$ of $R$ that
vanish on $L$. For $L\in\mathcal L(a)$ the private lemma `cut` shows three
facts. $R_L$ is a root set, $a$ is a Levi space for it, and its central space
is $L$. To see this, write $L$ as the space of a face $Q$ of $a$. Then
`CorrectionMatrix.face_roots` identifies $R_L$ with `leviRoots R Q`, and
`isRootSet_leviRoots` and `isLeviSpace_leviRoots_of_mem_faces` give the first two
facts. The central space is computed with `faceSpace_posSet_eq`,
`mem_centralSpace_iff` and `mem_leviSpaceOf_iff`. The nonzero restricted roots
of $R_L$ are among those of $R$, so the coordinate hypothesis restricts to
$R_L$. Now `coordinateExpansion` for $(R_L,a)$ gives
$$
(-1)^{n_L}\,\mathrm{familyZeroValue}(R_L,a,c_i(t))
  =\sum_{J\in\mathcal J_L}\mathrm{inverseClassSum}(C_L,n_L,J,b_L(i))(t),
$$
because the rank $\dim a-\dim\mathrm{centralSpace}(R_L)$ equals $n_L$. This is
the formula for $r^{\tilde L}_{\tilde M}(\gamma,a)$ on p. 282, grouped by the
classes $J$ as in (5). Distributing the factor $k_L$ over the sum turns the right side
of the estimate into $g(t)$.

*The germ.* The private lemma `contract` computes one summand. The map `rhoJ`
sends $B_i$ to the pure tensor of the germ of the class sum with $[B_i]_L$
(`Module.Basis.constr_basis`). Applying `LinearMap.lTensor` with $w_L$ and the
right unitor `TensorProduct.rid` gives $k_L$ times that germ. The factor
$(-1)^{n_L}$ commutes with $k_L$ and passes through `germ`, so the summand is
the germ of $k_L\cdot\mathrm{inverseClassSum}$. Linearity of `germ` over the
two finite sums (`map_sum`) then gives the germ of $g$.

**Zero, sums and multiples.** For $0$ the representative is $0$: the estimate
is `Equivalent.refl`, and every term of the tensor sum vanishes. For $x+y$ the
representative is the sum of the two representatives, with the estimate from
`Equivalent.add` and the radius hypothesis. For $z\cdot x$ it is $z$ times the
representative, with `Equivalent.smul`. In both cases the germ formula follows
from the linearity of `germ`, of the coefficient maps, of the contractions and
of the coercion from $U_J$, together with `Finset.sum_add_distrib` and
`Finset.smul_sum`.

## Dependencies

The proof uses `correctionExpansion` (module `CorrectionExpansionProof`),
`coordinateExpansion` (module `CoordinateExpansionProof`) and `classSum_mem`
(module `BasisSumLawsProof`), together with the root and face lemmas named
above. It does not prove the row estimates for weighted orbital integrals.
Those estimates are a hypothesis of the statement.
