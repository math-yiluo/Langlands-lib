# The Koszul differential and the Casimir homotopy on \(C_c^\infty(G)\otimes W\otimes\Lambda\mathfrak g_{\mathbb C}^*\)

This module, `Langlands.Representation.RealReductive.KoszulCasimirComplex`, writes the Koszul
differential \(d\) and Wigner's Casimir homotopy \(H\) of the complex
\(C_c^\infty(G)\otimes W\otimes\Lambda\mathfrak g_{\mathbb C}^*\) as square matrices whose entries are
operators on \(C_c^\infty(G)\), and proves the two identities that the Lefschetz relation
`Langlands.RealReductive.EulerPoincareCasimirCommutatorStatement` needs from them: Wigner's
identity \(dH+Hd=\Omega\otimes1-w\) and Cartan's formula. It also proves, in an arbitrary
algebra, the supertrace identity that turns Wigner's identity into a sum of twisted commutators.
The file does not state or prove the exactness of the relative Koszul resolution
\(R(\mathfrak g,K)\otimes_{R(K)}(\Lambda^\bullet\mathfrak p\otimes W)\to W\); the identities here are
the operator form of the Koszul complex that the proof of the Lefschetz relation uses instead.

## Sources

The complex \(\Lambda\mathfrak g_{\mathbb C}^*\otimes V\) with differential
\(d=\sum_j\alpha(e_j)\varepsilon(e^j)+d_\Lambda\) is the Chevalley–Eilenberg (Koszul) complex of
relative Lie algebra cohomology; \(H\) is the homotopy of Wigner's lemma: A. Borel and
N. Wallach, *Continuous cohomology, discrete subgroups, and representations of reductive
groups*, 2nd ed. (2000), Theorem I.4.1 and Theorem II.2.5(iii); D. Vogan and G. Zuckerman,
Compositio Math. 53 (1984), Proposition 5.4. The identities for \(d\) and \(H\) as elements of an
algebra with canonical anticommutation relations are those of
`Langlands.Algebra.CliffordWignerIdentity` (`dOp`, `hOp`, `dOp_mul_hOp_add`, `con_mul_dOp_add`).
Writing the complex as matrices over the operators of \(C_c^\infty(G)\), the twisted supertrace
argument and the statement `casimir_supertrace_eq` are not in a printed source; they are the
algebraic part of the derivation of the Lefschetz relation described in the Markdown of
`EulerPoincareCasimirCommutatorStatement` (its relation to the vanishing of
\((\mathfrak g,K)\)-cohomology of \(\pi\otimes F\) used by L. Clozel, Publ. Math. IHÉS 73 (1991),
pp. 114–115, and J.-P. Labesse, Math. Ann. 291 (1991), p. 616, is explained there).

## General algebra (namespace `Langlands.CliffordWigner`)

\(A\) is a ring with a complex algebra structure, \(L\) a complex Lie algebra, \(e\) a finite basis of
\(L\), and \(\varepsilon\colon L^*\to A\), \(\iota\colon L\to A\) linear maps (`ext`, `con`).

- `dOp_add_mul_hOp_sub_add` (**Wigner's identity for \(\alpha=T+M\), \(\beta=T-M\)**): if
  `IsCAR ext con`, the linear maps \(T,M\colon L\to A\) commute with all \(\varepsilon(\varphi)\),
  \(\iota(x)\) and with each other, both are Lie algebra maps
  (\(T(x)T(y)-T(y)T(x)=T[x,y]\)), and \(\sum_l a_l\otimes b_l\) is a symmetric \(L\)-invariant
  tensor, then
  \(d_{T+M}H_{T-M}+H_{T-M}d_{T+M}=\sum_lT(a_l)T(b_l)-\sum_lM(a_l)M(b_l)\). Proof: the identity
  `dOp_mul_hOp_add` of `CliffordWignerIdentity` for \(\alpha=T+M\), \(\beta=T-M\); the cross terms
  \(\sum_l T(a_l)M(b_l)-M(a_l)T(b_l)\) cancel by the symmetry of the tensor and the commutation
  of \(T\) with \(M\).
- `mul_dOp_eq_neg`: an element anticommuting with all \(\varepsilon(\varphi)\), \(\iota(x)\) and
  commuting with all \(\alpha(x)\) anticommutes with \(d_\alpha\).
- `map_dOp`: an algebra homomorphism \(f\) carries \(d_\alpha\) to \(d_{f\circ\alpha}\) built from
  \(f\circ\varepsilon\), \(f\circ\iota\).
- Definitions `koszulDOp ext con e T M` \(=d_{T+M}\) and `koszulHOp con T M a b`
  \(=H_{T-M}(a,b)=\sum_l(T-M)(b_l)\,\iota(a_l)\).
- `supertrace_anticomm_matrix_eq`: for square matrices over a ring \(R\) with an involutive map
  \(\sigma\), if \(\Gamma a=-a\Gamma\) and \(a\Theta=\Theta\,\sigma(a)\) (entrywise \(\sigma\)), then
  \(\sum_i(\Gamma(ab+ba)\Theta)_{ii}=-\sum_{i,j}\big(\sigma(\sigma(a_{ij}))\,y_{ji}-y_{ji}\,\sigma(a_{ij})\big)\)
  with \(y=\Gamma b\Theta\). Proof: expand the diagonal sums; \(\sum(\Gamma ba\Theta)_{ii}\) becomes
  \(\sum y_{ji}\sigma(a_{ij})\) by \(a\Theta=\Theta\sigma(a)\), and \(\sum(\Gamma ab\Theta)_{ii}\) becomes
  \(-\sum\sigma(\sigma(a_{ij}))y_{ji}\) by moving \(\Gamma\) across \(a\).
- `casimir_supertrace_eq` (**the supertrace of the Casimir relation**): for a ring involution
  \(\sigma\) of \(R\), a scalar matrix \(\Gamma\) (the image of a complex matrix), matrices
  \(d,H,P,\Theta\) over \(R\), \(t\in R\) and \(w\in\mathbb C\) with
  \(dH+Hd=t\cdot1-w\), \(P(dP)=dP\), \(P(HP)=HP\), \(\Gamma d=-d\Gamma\), \(\Gamma P=P\Gamma\),
  \(\Theta^2=1\), \(\Theta d=\sigma(d)\Theta\), \(\Theta P=\sigma(P)\Theta\), the trace
  \(\tau=\sum_i(\Gamma P\Theta)_{ii}\) satisfies
  \(t\tau-w\tau=-\sum_{i,j}\big(\sigma(\sigma((dP)_{ij}))\,(\Gamma HP\Theta)_{ji}-(\Gamma HP\Theta)_{ji}\,\sigma((dP)_{ij})\big)\).
  Proof: \(dP\cdot HP+HP\cdot dP=(dH+Hd)P=tP-wP\) by the two projection identities, \(\Gamma\)
  anticommutes with \(dP\), and \(dP\,\Theta=\Theta\,\sigma(dP)\) by the twist identities and
  \(\Theta^2=1\); then `supertrace_anticomm_matrix_eq` with \(a=dP\), \(b=HP\), and \(t\) (a scalar
  multiple of the identity) commutes with the scalar matrix \(\Gamma\)
  (`commute_diagonal_map_algebraMap`).

## Matrices over the operators of \(C_c^\infty(G)\) (namespace `Langlands.RealReductive.RealReductiveGroup`)

Write \(\mathcal A\) = `Module.End ℂ R.smoothTestFunctions` and \(\mathbb M\) for the square matrices
over \(\mathcal A\) indexed by \(\iota_W\times\iota_\Lambda\).

- `testScalar b` (an algebra homomorphism \(\operatorname{End}(V)\to\) matrices over \(\mathcal A\)):
  the matrix of \(f\) in the basis \(b\), with entries in \(\mathbb C\subseteq\mathcal A\)
  (`testScalar_apply`).
- `testDiagonal ι` (a linear map from \(\mathfrak g_{\mathbb C}\)): \(x\mapsto\operatorname{diag}(T_x,\dots,T_x)\),
  \(T_x\) = `envelopingTestAction (ι x)`; it is a Lie algebra map (`testDiagonal_lie`) and commutes
  with scalar matrices.
- For bases \(b_W\) of \(W\) and \(b_\Lambda\) of \(\Lambda\mathfrak g_{\mathbb C}^*\) (`DualExterior`):
  `koszulExterior` \(f\mapsto 1\otimes f\) and `koszulModule` \(f\mapsto f\otimes1\) (algebra
  homomorphisms into \(\mathbb M\)), which commute with each other and with the diagonal action;
  `koszulExt` \(\varphi\mapsto\varepsilon(\varphi)\) and `koszulContr` \(x\mapsto\iota(x)\) (the images
  of `extMul` and `contr` of `Langlands.Algebra.DualExteriorCAR`), satisfying the canonical
  anticommutation relations (`isCAR_koszul`); `lam_koszul` identifies the operator \(\lambda(x)\)
  built from them with `koszulExterior` of `lam`.
- `koszulModuleAction bW bΛ π` \(x\mapsto 1\otimes\pi(x)\), a Lie algebra map for a Lie
  homomorphism \(\pi\colon\mathfrak g_{\mathbb C}\to\operatorname{End}(W)\) (`koszulModuleAction_lie`).
- `koszulD bW bΛ π e` \(=\) `koszulDOp` with \(T\) = the diagonal action, \(M\) = `koszulModuleAction`;
  `koszulH bW bΛ π Y s'` \(=\) `koszulHOp` with \(a_l=s'_l\,(1\otimes Y_l)\), \(b_l=1\otimes Y_l\).
- `sum_testDiagonal_mul_testDiagonal` and `sum_koszulModuleAction_mul`: for any \(Y\), \(s'\),
  \(\sum_l s'_l\,T(1\otimes Y_l)T(1\otimes Y_l)\) is the scalar matrix of
  `envelopingTestAction (R.casimir Y s')`, and \(\sum_l s'_l\,M(1\otimes Y_l)M(1\otimes Y_l)=w\)
  when `UniversalEnvelopingAlgebra.lift ℂ π (R.casimir Y s') = algebraMap ℂ _ w`.
- `koszulD_mul_koszulH_add` (**Wigner's identity**): for an adapted basis \((Y,s')\) of a Casimir
  form (`IsAdaptedBasis`) and \(w\) as above,
  \(dH+Hd=\operatorname{diag}(\Omega)-w\), where \(\Omega\) acts by `envelopingTestAction`. Proof:
  `dOp_add_mul_hOp_sub_add`, with the invariance and symmetry of the Casimir tensor from
  `Langlands.Representation.RealReductive.CasimirTensorInvariance`
  (`CasimirForm.IsAdaptedBasis.sum_lie_tmul_add`, `sum_smul_tmul_symm`).
- `koszulContr_mul_koszulD_add` (**Cartan's formula**):
  \(\iota(x)d+d\iota(x)=\operatorname{diag}(T_x)+(1\otimes\pi(x))+1\otimes\lambda(x)\), from
  `con_mul_dOp_add` of `CliffordWignerIdentity`.
- `commute_diagonal_map_algebraMap`: a diagonal matrix with constant diagonal commutes with every
  matrix of scalars.
