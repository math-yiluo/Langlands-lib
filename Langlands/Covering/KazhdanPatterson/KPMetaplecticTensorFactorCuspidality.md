# Quasicuspidal metaplectic tensor products have quasicuspidal factors

Let \(F\) be a nonarchimedean local field, \(n\) an integer that is nonzero in \(F\), \(B\) a block
shape of \(r\) of positive length, and \(\sigma\) a central cover of \(\mathrm{GL}_r(F)\) by the
\(n\)-th roots of unity, compared with the block covers
\(\sigma_i\) = `twistedBlockCocycle B κ H c i` through the map data `m`. Let
\(\tau = (\pi_1 \otimes \cdots \otimes \pi_k)_\omega\) be a metaplectic tensor product on the
covered standard Levi of \(B\) (`IsGenuineMetaplecticTensorProduct`).

The main theorem `isKPQuasicuspidal_factor_of_kpMetaplecticTensor` states: if \(\tau\) is
quasicuspidal on the covered Levi (`IsKPLeviQuasicuspidal`: the coinvariants of every proper
relative lifted radical vanish) and the factor \(\pi_i\) is irreducible, then \(\pi_i\) is
quasicuspidal (`IsKPQuasicuspidal`: the coinvariants of the lifted radical of every proper
standard parabolic of the \(i\)-th block cover vanish). This is the converse of
`kpMetaplecticTensor_quasicuspidal`. Together they give the remark of Kaplan, Lapid and Zou
(*Classification of irreducible representations of metaplectic covers of the general linear group
over a non-archimedean local field*, Represent. Theory 27 (2023), §5.4) that a metaplectic tensor
product of irreducible representations is cuspidal exactly when every factor is. Kaplan, Lapid
and Zou call a representation cuspidal when all its proper Jacquet modules vanish. The Library
calls this condition quasicuspidal.

## Generic lemmas

The namespace `FactorCuspidality` gets these results.

- `relations_eq_top_of_le`: let \(\rho\) be an irreducible representation of \(G\), and let
  \(N_0\), \(U\), \(M\) be subgroups with \(M\) normalizing \(U\) and \(G = M N_0\) (in the form:
  for every \(g\) some \(t \in M\) has \(t^{-1} g \in N_0\)). If a nonzero \(N_0\)-stable subspace
  \(W\) consists of \(U\)-relations, then every vector is a \(U\)-relation. Proof: the span of the
  translates \(\rho(g) W\) is a nonzero subrepresentation, hence everything. Write
  \(g = t\,(t^{-1} g)\). Then \(\rho(g) W = \rho(t)\,\rho(t^{-1}g) W \subseteq \rho(t) W\), and
  \(\rho(t)\) preserves the \(U\)-relations because \(t\) normalizes \(U\).
- `finite_subset_compactOpen`: a closed subgroup \(U\) of a locally compact, totally
  disconnected Hausdorff topological group that is a limit of compact subgroups puts every
  finite subset of \(U\) into a compact open subgroup of \(U\). This is the hypothesis of the
  Library's exactness of coinvariants (`Jacquet.compactOpenFiniteContainment`).
- `mem_ker_of_injective`: under that hypothesis, an injective intertwiner into a smooth
  representation all of whose vectors are coinvariant relations has the same property on its
  source. This uses the exactness of coinvariants (`coinvariants_map_injective_of_smooth`).
- `relations_le_ker_comp`: if every element of \(N\) is the image of an element of \(\Gamma\)
  under \(j : \Gamma \to G\), then the \(N\)-relations of \(\rho\) are coinvariant relations of
  the pullback \(\rho \circ j\).
- `relations_eq_top_of_intertwining` combines these. Let \(\alpha\) be an irreducible
  representation of \(G\), \(H_p\) a normal subgroup of finite index, and \(U \le H_p\) a
  subgroup normalized by \(M\) with \(G = M H_p\) and the compact containment property. Let
  \(f\) be a nonzero intertwiner from \(\alpha|_{H_p}\) to the pullback of a smooth
  representation \(\tau\) along \(\iota : H_p \to L\), with \(\iota|_U\) continuous. If every
  vector of the pullback of \(\tau\) to \(U\) is a coinvariant relation, then every vector of
  \(\alpha\) is a \(U\)-relation. Proof: \(\alpha|_{H_p}\) is a finite sum of atoms
  (`FiniteIndexRestriction.exists_finite_atoms`). The map \(f\) is nonzero on some atom
  \(\theta\). Its kernel in \(\theta\) is a proper subrepresentation, so it is zero, and \(f\)
  is injective on \(\theta\). By `mem_ker_of_injective`, every vector of \(\theta\) is a
  \(U\)-relation of \(\theta\), hence of \(\alpha\). Finally `relations_eq_top_of_le` applies
  with \(N_0 = H_p\) and \(W = \theta\).
- `refinedParabolic_ne_top_of_block`: if the refinement of one block is proper, the refined
  parabolic of the whole refinement is proper. The element `Pi.mulSingle i g` lies in the
  refined parabolic only if \(g\) lies in the parabolic of block \(i\).

## The radical of a refinement of one block

Let \(S\) be a refinement of \(B\) that leaves every block \(j \ne i\) unrefined (one block).
`exists_coveredLeviBlockInclusion_eq_of_mem_refinedRadical` shows that every element \(x\) of the
relative lifted radical `kpLeviRefinedRadical σ D hn B S` is the image, under the block inclusion
`coveredLeviBlockInclusion B σ κ H c m i`, of an element \(u\) of the lifted radical of the
parabolic of shape \(S_i\) in the \(i\)-th block cover. The projection of \(x\) is
\(\mathrm{leviEmbedding}(g)\) for some \(g\) in the Levi of \(B\). By
`Parabolic.flattenedUnipotentComparison` the element \(g\) lies in the refined unipotent subgroup.
Its blocks \(j \ne i\) are trivial, because the unipotent subgroup of a one-block shape is trivial
(`BlockShape.singleBlock_unipotentSubgroup_eq_bot`). Let \(u\) be the canonical lift of the
\(i\)-th block of \(g\). Its image lies in the relative lifted radical
(`coveredLeviBlockInclusion_mem_refinedRadical`) and has the same projection as \(x\). Elements of
the lifted radical are determined by their projections, so the image of \(u\) is \(x\).

## The main theorem

Given a proper block shape \(C\) of the \(i\)-th block, the proof takes the refinement \(S\) that
is \(C\) at \(i\) and one block elsewhere. Its refined parabolic is proper, so every vector of
\(\tau\) is a relation for the relative lifted radical of \(S\). The proof then applies
`relations_eq_top_of_intertwining` with these choices:

- \(G\) is the \(i\)-th block cover and \(\alpha = \pi_i\);
- \(H_p\) is the determinant-power preimage `powerFactorPreimage B n κ H c i`, normal of finite
  index (`determinantPowerSubgroup_finiteIndex`);
- \(U\) and \(M\) are the lifted radical and the covered Levi of the parabolic triple of \(C\);
- the decomposition \(G = M H_p\) holds because the determinant is surjective on the covered Levi
  (`exists_leviPreimage_determinant`);
- the compact containment property comes from `kpParabolic_radical_isLimitOfCompactSubgroups`;
- the intertwiner \(f\) from \(\pi_i|_{H_p}\) to \(\tau\) along the block inclusion comes from
  `IsGenuineMetaplecticTensorProduct.exists_blockIntertwiner`;
- the block inclusion is continuous on \(U\). On the determinant-power preimage it agrees with
  the continuous map through the determinant-power presentation of the covered Levi
  (`coveredLeviPowerEquiv_projection_mulSingle`, `localAmbientPowerPresentation_isOpenQuotientMap`);
- every vector of \(\tau\) is a relation for the pullback to \(U\) by `relations_le_ker_comp` and
  the radical lemma above.

The conclusion is that every vector of \(\pi_i\) is a \(U\)-relation, so the coinvariants vanish.
