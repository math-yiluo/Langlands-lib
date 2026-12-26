# Proof of the rational torus of the compact endoscopic element

`Langlands.Endoscopy.Weighted.diagramCompactTorusStatement` proves
[`DiagramCompactTorusStatement`](DiagramCompactTorus.md). The argument is the
one on the statement page (Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §§4.2, 5.1, 5.3). For the bound, the proof takes the route through the
surjectivity of `D.ξ` that the statement page's argument allows, and does not
use `Q.pair.B` and `Q.torus.W`.

Write \(K=F^{\rm sep}\), \(H=\) `D.H`, and \(u:U\to H\) for the reference
maximal torus `D.u`. The hypotheses give \(\gamma=h\,u(t)\,h^{-1}\) with
\(h\in H(K)\), \(t\in U(K)\), and \(\gamma=u_0\epsilon\) with commuting factors.
The helper lemmas are in the namespace
`Langlands.Endoscopy.Weighted.DiagramCompactTorusProof`.

## The centralizer over the separable closure

`centralizer_eq`: when the centralizer of \(\gamma\) in \(H(K)\) is commutative,
it equals \(h\,u(U(K))\,h^{-1}\). This conjugate torus commutes with \(\gamma\)
because \(U\) is commutative. Conversely, take \(x\) in the centralizer. Then
\(h^{-1}xh\) commutes with every point of \(u(U(K))\), because the centralizer
is commutative and contains \(h\,u(U(K))\,h^{-1}\).
`DiagramGeometricClassProof.mem_range_of_commute` (a point commuting with a
maximal torus on \(K\)-points lies in it) puts \(h^{-1}xh\) in \(u(U(K))\).

## Galois invariance and descent

Let \(s\) be the \(K\)-rational point of the base change \(H_K\) with coefficient
point \(h\), and \(i'=u_K\circ\operatorname{inn}(s)\). This is a maximal torus
of \(H_K\) by `maximalTorusBaseChangeForward` and `IsMaximalTorus.comp_iso`.

- `radicalGaloisHom_conj` computes the Galois translate of \(i'\) by \(\sigma\)
  with `descentBasePoint_innerIso` and `descentBaseChangeIso_naturality`. Up to
  an isomorphism of the source, it is \(u_K\) followed by the inner automorphism
  at the translated base point.
  `baseChangeCoeffEquiv_descentBasePoint` identifies the coefficient point of
  the translated base point as \(\sigma(h)\).
- `baseChangeCoeffEquiv_conj` and `range_rationalPoints_conj` express the
  \(K\)-points of these inclusions as \(h\,u(U(K))\,h^{-1}\) and
  \(\sigma(h)\,u(U(K))\,\sigma(h)^{-1}\).
- `Z.RationalH` says \(\sigma(\gamma)=c_\sigma\gamma\) with \(c_\sigma\) central
  (`Z.centerH`). Then \(\sigma\) preserves the centralizer of \(\gamma\)
  (`smul_mem_centralizer`). Since \(u\) commutes with the Galois action
  (`affinePointsTarget_smul`), `map_conj_smul` shows that both conjugates equal
  the centralizer.
- `range_eq_of_rationalPoints` concludes that the two closed smooth subgroups of
  \(H_K\) have the same range on every test scheme. Over a separably closed
  field, `exists_factor_of_rationalPoints_of_isSepClosed` factors each through
  the other, and `range_le_of_comp` turns a factorization into an inclusion of
  ranges. This is `galois_range_eq`.

`exists_descent` feeds this invariance into
`Descent.GaloisInvariantClosedSubgroup.overlap_range_eq` and
`IsMaximalTorus.exists_descent_of_overlap_range_eq`. The result is a rational
maximal torus \(j:R\to H\) and an isomorphism \(e:R_K\cong U_K\) with
\(j_K=e\circ u_K\circ\operatorname{inn}(s)\). By `range_affinePointsTarget_eq`,
the \(K\)-points of \(j\) are \(h\,u(U(K))\,h^{-1}\), hence the full
centralizer of \(\gamma\).

## The connected centralizer of \(\epsilon\)

Since \(u_0\) and \(\epsilon\) commute, \(\epsilon\) commutes with \(\gamma\).
Hence \(\epsilon\) lies in the commutative centralizer, and it commutes with
every point of \(j(R(K))\). `exists_factor` uses this as follows.

- `Q.pair.adj` acts on \(H(K)\) by conjugation by \(\epsilon\) (`Q.pair.acts`),
  so \(j\circ\mathrm{adj}\) and \(j\) agree on \(K\)-points. `ext_geometric`
  gives \(j\circ\mathrm{adj}=j\). The base change along \(F\to K\) is faithful
  because the extension is fpqc. Over the algebraically closed field \(K\), a
  homomorphism out of a reduced group is determined by its rational points
  (`ext_points`, through `hom_ext_rationalPoints`). These two lemmas are
  adapted from the private lemmas of the same names in
  [`DiagramEpsilonTorusProof`](DiagramEpsilonTorusProof.md).
- \(R\) is connected, so
  `FixedLeviCentralizerProof.exists_lift_of_isConnectedFixed` factors
  \(j=j'\circ k\) through the neutral fixed group \(k=\) `Q.pair.k`
  (`Q.pair.neutral`).
- \(k\) is a monomorphism: in `IsConnectedFixed` it is an open immersion
  followed by the representing inclusion. By `HomImage.isClosedSubgroup_of_mono`
  it is a closed subgroup. `IsClosedSubgroup.of_comp` makes \(j'\) closed.
  Maximality of \(j'\) in \(E\) follows from maximality of \(j\) in \(H\), by
  composing every competing torus of \(E\) with \(k\).

The fields `maximal`, `ambient`, `centralizer` and `epsilon` follow.

## The rational topologically unipotent point

`exists_rational_unipotent` applies to the closed subgroup \(\iota=j'\circ k\).
Since \(u_0\) commutes with \(\gamma\), it lies in the centralizer, so
\(u_0=\iota(y)\) with \(y\in R(K)\). The map \(\iota\) is injective on
\(K\)-points (`DiagramGeometricClassProof.affinePointsTarget_injective`) and
commutes with the Galois action, so \(y\) is Galois fixed because \(u_0\) is.
Composing `rationalCoeffEquiv` with `GaloisPoint.algebraicFixedEquiv` gives
\(x\in R(F)\) with image \(y\). The naturality `twistRationalMap_map` gives
the field `unipotent`.

For `top`, the map \(x\mapsto\) `twistRationalMap` \((\iota(x))\) is a
topological embedding of \(R(F)\) into \(H(K)\). The map on rational points of
a closed immersion is an embedding (`isEmbedding_rationalPointMap`), and
`twistRationalMap` is an embedding (`isEmbedding_twistRationalMap`, from
`GaloisPoint.rationalFixedHomeomorph` and the isometric inclusion of \(F\) in
\(K\) with the spectral norm). The image of \(x^{p^n}\) is \(u_0^{p^n}\), which
tends to \(1\). Hence \(x^{p^n}\to 1\). `twistRationalMap_map` and
`isEmbedding_twistRationalMap` repeat the private lemmas `natural` and
`embedding` of [`JordanNeutral`](JordanNeutral.md).

## The exponential bound

**Ranks.** `splitTorus_card_le_of_surjective`: let
\(f:\mathbb G_m^I\to\mathbb G_m^J\) be a homomorphism over a field \(k\) of
characteristic zero that is surjective on \(k\)-points. Then
\(|J|\le|I|\). The proof shows that the row map
`splitTorus.characterRows f` \(:\mathbb Z^J\to\mathbb Z^I\) is injective.
Let \(m\) be the integer matrix of \(f\) (`splitTorus.characterMatrix`), and
let \(n\) be in the kernel of the row map, that is,
\(\sum_j m_{ji}n_j=0\) for every \(i\).

1. Pick a \(k\)-point \(x\) whose image has coordinates \(2^{n_j}\). Call its
   coordinates \(\tau_i\).
2. By `splitTorus.affinePointsEquiv_comp`,
   \[
     2^{\sum_j n_j^2}=\prod_j\bigl(2^{n_j}\bigr)^{n_j}
       =\prod_i\tau_i^{\sum_j m_{ji}n_j}=1 .
   \]
3. In characteristic zero this forces \(\sum_j n_j^2=0\), so \(n=0\).

An injective map of free \(\mathbb Z\)-modules bounds the ranks.

**Lie dimensions.** `finrank_lieKernel_eq_card`: if \(X\) becomes isomorphic
to \(\mathbb G_m^J\) over an extension field, then the Lie dimension of \(X\)
is \(|J|\). The dimension is invariant under base change
(`TorusExistence.finrank_lieKernel_baseChange`) and under isomorphism
(`Lie.targetEquiv`), and `splitTorus.finrank_lieKernel` computes it for
\(\mathbb G_m^J\).

**The quotient map.** `card_le_of_surjective` applies the rank lemma to
`D.ξ` in split coordinates over \(K\). Its surjectivity on \(K\)-points is the
first half of `D.quotient`. The splittings over \(K\) come from
`isSplitTorus_baseChange_separableClosure`.

**Assembly.** `waldspurgerGroupBound_of_quotient`, with \(T=\) `D.T` maximal
in \(G=\) `D.G`:

- `WaldspurgerGroupBound.of_closedSubgroup` passes the bound from \(G\) to
  \(T\). Over \(\bar F\) the torus \(T\) is split, say \(T_{\bar F}\cong
  \mathbb G_m^{J_T}\). Testing with this isomorphism gives the Waldspurger bound
  for rank \(|J_T|\) and the Lie dimension of \(T\).
- Let \(i:\mathbb G_m^I\to R_{\bar F}\) be a closed split torus, and
  \(R_{\bar F}\cong\mathbb G_m^{I_R}\). Then \(|I|\le|I_R|\)
  (`splitTorus.card_le_of_mono`).
- Let \(I_U\) and \(I_T\) index the splittings of \(U\) and \(T\) over \(K\).
  Using \(e\),
  \(\dim\operatorname{Lie}R=|I_R|=|I_U|\le|I_T|=\dim\operatorname{Lie}T=|J_T|\).
- `waldspurgerBound_mono` turns the bound for \(T\) into the bound for
  \(i\): the bound is monotone in rank and dimension.

The main theorem assembles these pieces into `DiagramCompactTorus Q gamma u₀`.
