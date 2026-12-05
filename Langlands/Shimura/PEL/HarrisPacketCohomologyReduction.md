# The cohomology of the Harris discrete-series packet from its decomposition

The module `Langlands.Shimura.PEL.HarrisPacketCohomologyReduction` splits
`Langlands.Shimura.KottwitzReal.HarrisPacketCohomologyStatement` (module
`Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs`) into a decomposition
statement and a statement about the cohomology of one irreducible summand, and
proves that the two together imply it. It states the two propositions and does
not prove them.

## Setting

Throughout, `D` is central simple unitary data, `C` Harris signature charts, and
`ρ` an algebraic representation on a space `W` over a field `L` embedded in
\(\mathbb C\); \(\xi\) is the coefficient module \(\mathbb C\otimes_L W\) with
the `K∞`-action `D.coefficientKRepresentation C ρ` and the Lie algebra action
`D.coefficientLie ρ`. Here \(G\) is the group of real points of
`D.rationalInvolution`, `K∞` is `D.archimedeanCentralizer C` and \(\mathfrak g\)
is `D.complexLieAlgebra`. The propositions have the hypotheses of the packet
statement: `IsIrreducibleCoefficient D ρ`, a character \(\chi\) of the real centre
by which \(\xi\) acts (`HasCentralCharacter σ (D.coefficientRepresentation ρ) χ`),
a Haar measure \(\mu\) on `normOne σ`, and a packet member \(P\)
(`IsPacketMember D C ρ μ χ P`: essentially discrete series, central character
\(\chi^{-1}\), and the infinitesimal character of the contragredient of \(\xi\)).
The `(𝔤, K∞)`-module of \(P\) is `P.finitePart.toSubmodule`, the
`K∞`-finite vectors, with `P.compactAction` and `P.lie`. The five universe
parameters `u v w a h` are those of the packet statement.

For a subspace \(S\) of the `K∞`-finite vectors stable under `K∞` and
\(\mathfrak g\), the restricted actions are
`HarishChandraPair.restrictCompactAction P.compactAction S hK` (defined in this
module through Mathlib's `Subrepresentation.toRepresentation`) and
`HarishChandraPair.restrictLieAction P.lie S hL`. Irreducibility of a
`(𝔤, K∞)`-module is `Langlands.Archimedean.IsIrreducibleGKModule`: the space is
nonzero and its only subspaces stable under both actions are \(0\) and itself.

## The two propositions

- `HarrisPacketDecompositionStatement D C ρ`: for every packet member \(P\) there
  are subspaces \(S_0,\dots,S_{c-1}\) of its `K∞`-finite vectors, where
  \(c\) = `componentCount σ` is the number of connected components of
  \(G/Z(\mathbb R)\), each stable under `K∞` and \(\mathfrak g\), such that
  the `K∞`-finite vectors are their internal direct sum (`DirectSum.IsInternal`)
  and each \(S_j\) with the restricted actions is irreducible.
- `HarrisPacketSummandCohomologyStatement D C ρ`: for every packet member \(P\)
  and every subspace \(S\) of its `K∞`-finite vectors stable under `K∞` and
  \(\mathfrak g\) and irreducible with the restricted actions, the relative Lie
  algebra cohomology `(D.archimedeanPair C).tensorCohomology` of \(S\otimes\xi\)
  has dimension \(1\) in degree \(n-1\) and \(0\) in every other degree.

`HarrisPacketSummandCohomologyStatement` and
`HarrisPacketCohomologyReductionStatement` take the instance
`[FiniteDimensional L W]`, as does the packet statement itself;
`HarrisPacketDecompositionStatement` is formulated without it, since it does not
involve the coefficients beyond the hypotheses on \(P\).

`HarrisPacketCohomologyReductionStatement D C ρ` is the implication
decomposition \(\to\) summand cohomology \(\to\) packet statement, and
`harrisPacketCohomologyReduction` proves it.

## Sources

Kottwitz (1992, printed p. 659, after Lemma 3.2) proves Lemma 3.2 with
Borel–Wallach, Chapter II, Theorem 5.3 and adds two remarks: \(K_\infty/Z(\mathbb R)\)
is connected, so that \(K_\infty\) may be replaced by its Lie algebra in the
computation of \(H^*(\mathfrak g, K_\infty; \pi_\infty\otimes\xi)\), and
\(\pi_\infty\) decomposes as a direct sum of \(|\pi_0(G(\mathbb R)/Z(\mathbb R))|\)
irreducible pairwise non-isomorphic \((\mathfrak g, K_\infty)\)-modules. The
second remark is `HarrisPacketDecompositionStatement` (without the
non-isomorphism, which the reduction does not use); Borel–Wallach II.5.5–5.6
give the finite decomposition of an irreducible admissible module under an open
normal subgroup.

Borel–Wallach, Chapter II, Theorem 5.3 (printed p. 41) concerns a connected
semisimple group with a compact Cartan subgroup, a discrete-series representation
in the class \(\omega_\Lambda\) with module of `K`-finite vectors \(H\), and an
irreducible finite-dimensional representation \(F\). If the highest weight of
\(F\) is \(\Lambda-\rho\), then
\(\dim\mathrm{Ext}^i_{\mathfrak g,K}(F,H)=\delta_{i,q}\) with
\(q=\tfrac12\dim G/K\), and its equation (1) identifies
\(\mathrm{Ext}^i_{\mathfrak g,K}(F,H)\) with
\(H^i(\mathfrak g,\mathfrak k;F^*\otimes H)\); for other highest weights all these
groups vanish. Theorem 5.4 (printed p. 41) gives the vanishing outside degree
\(q\) for a discrete series of a reductive group whose identity component has
compact centre, and Proposition 5.7 (printed pp. 42–43) adds the bound
\(\dim H^q\le 1\) when \(F\) stays irreducible on the identity component.

`HarrisPacketSummandCohomologyStatement` is what these results give for one
summand. The passage is the following; the module does not formalize it. Let
\(S\) be a subspace of the `K∞`-finite vectors of a packet member \(P\), stable
under `K∞` and \(\mathfrak g\) and irreducible.

- The normalized group. By `splitCentreEquiv`
  (`Langlands.Shimura.PEL.HarrisKottwitzSplitCentre`), \(G\) is the product of
  the group \(A\) of positive real scalars and \(G_1\) = `normOne σ`, the slice
  \(|\nu|=1\); this is the group on which the packet condition gives unitarity
  and square-integrable matrix coefficients. The scalars in \(A\) are central
  and lie in `K∞`, and they act on \(P\) through \(\chi^{-1}\), that is, by
  scalars. The multiplier is positive on `K∞`, since an element commuting with
  \(h\) multiplies the positive definite form \(\langle x,h(i)y\rangle\) by its
  multiplier (for the model group `HarrisRealGroup` this is
  `Langlands.Shimura.harrisKInfinity_multiplier_pos`), so \(K_\infty=A\,K_1\)
  with \(K_1=K_\infty\cap G_1\) compact, and
  \(\mathfrak g=\mathfrak a\oplus\mathfrak g_1\) with \(\mathfrak a\) acting by
  scalars. Hence the `K∞`-finite vectors of \(P\) are its \(K_1\)-finite vectors,
  and a subspace is stable under `K∞` and \(\mathfrak g\) exactly when it is
  stable under \(K_1\) and \(\mathfrak g_1\). In particular \(S\) is irreducible
  as a \((\mathfrak g_1,K_1)\)-module, and \(P\) restricted to \(G_1\) is
  irreducible.
- The connected summand. By Kottwitz's first remark \(K_\infty/Z(\mathbb R)\) is
  connected, so \(K_\infty\) lies in the open normal subgroup
  \(G^+=Z(\mathbb R)\,G^\circ\) of finite index, \(G^\circ\) the identity
  component. The group \(Z_1=Z(\mathbb R)\cap G_1\) is a product of circles, so
  \(G_1^+=G_1\cap G^+=Z_1\,G_1^\circ\) is a connected open normal subgroup of
  finite index in \(G_1\) with compact centre. Since \(G^+=A\,G_1^+\) and
  \(A\subset K_\infty\subset G^+\), the group \(G_1^+\) acts transitively on the
  ball \(G^+/K_\infty\) described below, with stabilizer \(K_1\) at the base
  point, so \(K_1\) is a maximal compact subgroup of \(G_1^+\). Let \(K_1'\) be a
  maximal compact subgroup of \(G_1\) containing \(K_1\); then
  \(K_1'\cap G_1^+\) is a compact subgroup of \(G_1^+\) containing \(K_1\), so
  it equals \(K_1\), and \(K_1\) has finite index in \(K_1'\), so the
  \(K_1\)-finite vectors are the \(K_1'\)-finite vectors. Borel–Wallach II.5.5
  and II.5.6 for \(L=G_1\), \(L'=G_1^+\) and \(K=K_1'\), \(K'=K_1\) show that
  the restriction of \(P\) to \(G_1^+\) is a finite direct sum of irreducible
  admissible representations and that the \((\mathfrak g_1,K_1)\)-module of
  `K∞`-finite vectors of \(P\) is the direct sum of their
  \((\mathfrak g_1,K_1)\)-modules. Square integrability passes to these summands
  by restriction of matrix coefficients to the open subgroup \(G_1^+\), so they
  are discrete series of \(G_1^+\). Since \(S\) is irreducible, it is isomorphic
  to the module of one of them.
- The cancelling central characters. The centre \(Z(\mathbb R)\) acts on \(P\)
  by \(\chi^{-1}\) and on \(\xi\) by \(\chi\), so it acts trivially on
  \(S\otimes\xi\). As \(\mathfrak a\subset\mathfrak k\), the spaces
  \(\mathfrak g/\mathfrak k\) and \(\mathfrak g_1/\mathfrak k_1\) agree, and as
  \(A\) acts trivially on \(S\otimes\xi\) and on \(\mathfrak g/\mathfrak k\),
  `K∞`-invariance of a cochain is \(K_1\)-invariance. So the relative cochain
  complexes agree, and
  \(H^*(\mathfrak g,K_\infty;S\otimes\xi)=H^*(\mathfrak g_1,K_1;S\otimes\xi)\),
  the cohomology for the connected group \(M=G_1^+\), whose centre is compact as
  II.5.4 and II.5.7 require. The centre of \(M\) also acts trivially on
  \(S\otimes\xi\), and \(S\) and \(\xi\) stay irreducible under the semisimple
  derived group of \(M\), on which Theorem 5.3 is applied, as in the proofs of
  II.5.4 and II.5.7.
- The degrees. For \(M\), Theorem 5.4 gives the vanishing outside degree \(q\)
  and Proposition 5.7 the bound \(\dim H^q\le1\). The value \(1\) in degree
  \(q\) is Theorem 5.3(b) with \(F=\xi^*\), the dual of the coefficient: by
  equation (1) the cohomology of \(S\otimes\xi\) is \(\mathrm{Ext}^*(\xi^*,S)\),
  and the highest weight of \(\xi^*\) is \(\Lambda-\rho\) because \(S\) has the
  infinitesimal character of the contragredient of \(\xi\). Since \(K_1\) is
  connected (because \(K_1/Z_1=K_\infty/Z(\mathbb R)\) and \(Z_1\) are), it may be replaced by its Lie
  algebra, as Kottwitz remarks. Here
  \(q=\tfrac12\dim_{\mathbb R}G_1^+/K_1=\tfrac12\dim_{\mathbb R}G^+/K_\infty\).
  For the Harris similitude group the signature is \((1,n-1)\) at one real place
  and definite at the others, so \(G^+/K_\infty\) is the ball of complex
  dimension \(n-1\) and \(q=n-1\). The whole quotient \(G/K_\infty\) is the
  disjoint union of `componentCount σ` translates of this ball; in the case
  \(n=2\), \(E=\mathbb Q\) of signature \((1,1)\) the second component is the
  translate by a point of negative multiplier.

## Proof of the reduction

The general part is in namespace `Langlands.Archimedean.HarishChandraPair`. Let
\(V\) be the internal direct sum of finitely many subspaces \(S_j\), each stable
under a group representation \(\rho\) of \(K\) and a Lie algebra action \(\pi\),
and let \(e:\bigoplus_j S_j\to V\) be the resulting linear isomorphism
(`LinearEquiv.ofBijective (DirectSum.coeLinearMap S) h`).

- `isInternal_symm_apply_map`: the components of \(e^{-1}\) commute with every
  linear map \(f\) of \(V\) preserving all \(S_j\). This is checked on
  \(e(x)\) by induction on \(x\in\bigoplus_j S_j\), with Mathlib's
  `DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem` and
  `..._of_mem_ne` on single summands.
- `isInternal_sum_symm_apply`: \(\sum_j e^{-1}(v)_j = v\), from
  `DirectSum.sum_univ_of`.
- `isInternalInclusion` and `isInternalProjection` are the inclusion of \(S_j\)
  and the component \(v\mapsto e^{-1}(v)_j\) as `coefficientIntertwiners`; the
  projection intertwines both actions by `isInternal_symm_apply_map` applied to
  \(\rho(k)\) and \(\pi(X)\).
The next two declarations take a finite index type (`[Fintype J]`, besides
the `[DecidableEq J]` of the section), a finite-dimensional tensor factor
\(W\) (`[Module.Finite ℂ W]`) and finite-dimensional cohomology of
\(V\otimes W\) in the degree \(q\) considered
(`[Module.Finite ℂ (P.tensorCohomology ρ π σK σ q)]`); the last two are also
hypotheses of the Library's `tensorCohomologyEquivDirectSumOfProjections`.

- `tensorCohomologyEquivDirectSumOfIsInternal` applies the Library's
  `tensorCohomologyEquivDirectSumOfProjections`
  (`Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaReduction`). Its
  hypotheses: each projection retracts its inclusion
  (`ofBijective_coeLinearMap_same`); the projection onto \(S_j\) kills \(S_k\)
  for \(k\ne j\) (`ofBijective_coeLinearMap_of_ne`); the projections separate
  points, since \(e^{-1}(v)=0\) forces \(v=0\); and a cocycle \(c\) of positive
  degree whose components \((\iota_j p_j\otimes 1)\circ c\) are coboundaries
  \(d b_j\) is the coboundary of \(\sum_j b_j\), because the differential is
  linear, cochains form a submodule, and \(\sum_j \iota_j p_j\otimes 1\) is the
  identity of \(V\otimes W\) (checked on pure tensors with
  `isInternal_sum_symm_apply` and `TensorProduct.sum_tmul`).
- `finrank_tensorCohomology_of_isInternal`: the dimension of the cohomology of
  \(V\otimes W\) in degree \(q\) is the sum over \(j\) of the dimensions for
  \(S_j\otimes W\). Each summand is
  finite-dimensional as the image of the direct sum under
  `DirectSum.component`, and `Module.finrank_directSum` gives the sum.

`harrisPacketCohomologyReduction` takes the decomposition \(S_0,\dots,S_{c-1}\)
of a packet member from the first proposition; the cohomology of \(P\) is
finite-dimensional by `finiteDimensional_relativeCohomology`
(`Langlands.Shimura.PEL.HarrisKottwitzCohomologyFiniteness`), so its dimension in
degree \(i\) is \(\sum_{j<c}\dim H^i(S_j\otimes\xi)\). The second proposition
gives each term as \(1\) if \(i=n-1\) and \(0\) otherwise, so the sum is \(c\)
if \(i=n-1\) and \(0\) otherwise, which is `HarrisPacketCohomologyStatement`.

## References

- R. E. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. 108 (1992), 653–665: printed p. 659, the two
  remarks after Lemma 3.2.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed., AMS 2000: Chapter II,
  Theorem 5.3 (printed p. 41), Theorem 5.4, Lemmas 5.5–5.6 and Proposition 5.7
  (printed pp. 41–43).
