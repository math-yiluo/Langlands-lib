# Double cosets of the lifted Borel and the lifted unipotent group in a cover of GL

This module collects the topological and geometric facts about a cover
\(\widetilde G\) of \(\mathrm{GL}_{r+1}(F)\) that the computation of
Whittaker functionals on its genuine principal series uses (module
`Langlands.Covering.KazhdanPatterson.KPWhittakerDimensionProof`). The
cover is `σ.Extension` for a central cocycle `σ` on `GeneralLinear (r + 1) F`
with values in `rootsOfUnity n F`, with the topology `D.topology` of a
local splitting `D : LocalSplitData (projection σ)`, over a
nonarchimedean local field `F`, and \((n:F)\ne0\). The orbit ordering
and stabilizers supply the geometry for a support-filtration computation
as in Bernstein and Zelevinsky, *Induced representations of reductive
p-adic groups I*, §5. Kazhdan and Patterson cite the geometric lemma
in the proof of Lemma I.3.2 of *Metaplectic forms*, printed p. 75
(PDF p. 42). The results below are derived from the indicated Library
declarations.

Notation: \(q\) is `projection σ`; `kpBorel σ` is the preimage
\(\widetilde B=q^{-1}(B)\) of the upper triangular group;
`kpWhittakerSubgroup σ D hn` (module
`Langlands.Covering.KazhdanPatterson.GenuinePrincipalSeries`) is the
radical \(\widetilde N\) of `kpParabolicTriple σ D hn
(BlockShape.singletons (r + 1))`, which `kpWhittakerSubgroup_eq_range`
identifies with the image of `kpUnipotentSection σ hn`, the canonical
section of \(q\) over the upper unipotent group \(N\) given by
`blockUnipotentSplitting`.

## Generic facts on finite-kernel quotients and closed decompositions

For a continuous open surjective homomorphism \(q:E\to G\) of
topological groups with finite kernel, \(E\) locally compact and \(G\)
Hausdorff:

- `isCompact_preimage_of_finite_ker`: preimages of compact sets are
  compact. A compact \(K\subseteq G\) is covered by finitely many left
  translates of \(q(\operatorname{int}W)\) for a compact identity
  neighbourhood \(W\) of \(E\)
  (`compact_covered_by_mul_left_translates`), so \(q^{-1}(K)\) is a
  closed subset of finitely many sets \(l^{-1}zW\) with \(z\) in the
  kernel.
- `sigmaCompactSpace_of_finite_ker`: if \(G\) is sigma-compact, so is
  \(E\).
- `compactSpace_leftQuotient_comap`: if the image of a compact
  \(K\subseteq G\) in \(P\backslash G\) is everything, then
  \(q^{-1}(P)\backslash E\) is compact.

For a closed decomposition `T : ClosedSemidirect.Triple G`
(\(P=MU\)) of a locally compact sigma-compact group:

- `continuous_triple_projection`: the projection \(P\to M\) is
  continuous. The composite \(M\to P\to P/U\) is a continuous bijective
  homomorphism from a sigma-compact group onto a locally compact
  Hausdorff group, hence open (Mathlib's
  `MonoidHom.isOpenMap_of_sigmaCompact`), and the projection factors
  through its inverse.
- `isSmooth_trivialRadicalCharacter_covariance`: if moreover \(G\) is
  nonarchimedean, the normalized inducing representation
  `(trivialRadicalCharacter T).covariance T.halfModulus ρ`,
  \(um\mapsto\delta_P^{1/2}(m)\rho(m)\), is smooth for every smooth
  \(\rho\) of \(M\): it is the twist of \(\rho\circ\mathrm{pr}\) by a
  character whose kernel is the preimage of the open kernel of the half
  modulus (`isOpen_ker_halfModulus`).

## The cover

- `finite_ker_projection_set`: the kernel of \(q\) is finite, being the
  image of \(\mu_n(F)\).
- `sigmaCompactSpace_extension` gives sigma-compactness of the cover from properness of the projection. `kpParabolicTriple_singletons_P` identifies the parabolic for the singleton block shape with the lifted Borel.
- `kpCompactSpace_leftQuotient`: \(\widetilde B\backslash\widetilde G\)
  is compact, from the compact set and its surjection onto
  \(B\backslash G\) of `AllField.Parabolic.isCompact_integralRange` and
  `AllField.Parabolic.quotientMap_image_integralRange`.
- `kpWhittakerSubgroup_le_kpBorel`: \(\widetilde N\subseteq\widetilde B\).

## Bruhat decomposition on the cover

`kpBruhat_bijective`: \(w\mapsto\widetilde B\,s(w)^{-1}\widetilde N\),
where \(s(w)\) is `sectionMap σ` of the permutation matrix of \(w\), is a
bijection from `Geometric.MinimalRepresentatives` (singleton blocks) onto
the \((\widetilde B,\widetilde N)\) double cosets. It is the linear
statement `AllField.Whittaker.unipotentOrbit` transported by \(q\):
injectivity projects a relation between double cosets, and surjectivity
lifts the unipotent factor of a linear relation by
`kpUnipotentSection`.

`kpOrbitOrdering`: there are \(m\), an ordering
`s : Geometric.OrderedDoubleCosets (kpBorel σ) (kpWhittakerSubgroup σ D hn) m`
of the double cosets with open initial unions, and
`e : Fin m ≃ MinimalRepresentatives` with `s.representative i =
sectionMap σ (permutation (r + 1) F (e i).val)`. The ordering is
`Geometric.closedSubgroupOrbitOrdering` for the closed subgroups
\(\widetilde B,\widetilde N\) of the nonarchimedean, locally compact,
Hausdorff, sigma-compact cover (finitely many double cosets by
`kpBruhat_bijective`); `OrderedDoubleCosets.classifiedRepresentatives`
replaces its representatives by the lifted permutation matrices.

## The lifted unipotent group

`kpWhittakerProjection` and `kpWhittakerLift` are mutually inverse
continuous homomorphisms between \(\widetilde N\) and the upper
unipotent group (`continuous_blockUnipotentSplitting` for the lift).

- `kpWhittakerSubgroup_compactContainment` transports
  `AllField.GeneralLinear.upperUnipotentCompactContainment` to put
  every compact subset of \(\widetilde N\) in a single compact open
  subgroup. It gives `kpWhittakerSubgroup_isLimitOfCompactSubgroups`,
  whose `IsLimitOfCompactSubgroups ⊤` condition requires a compact
  subgroup containing the entire compact subset.
- `kpWhittakerSubgroup_compactOpenCover` applies compact containment to
  singletons to put every element of \(\widetilde N\) in a compact open
  subgroup.
- `kpWhittakerSubgroup_compactOpenBasis` gives a basis of compact open
  subgroups at the identity of \(\widetilde N\) (`compactOpenSubgroupBasis`,
  as \(\widetilde N\) is closed in a nonarchimedean locally compact group).
- `continuous_kpWhittakerCharacter` and `isOpen_ker_kpWhittakerCharacter`
  show that `kpWhittakerCharacter σ D hn ψ` is continuous with open
  kernel. It is `Whittaker.standardCharacter ψ r` composed with the
  projection (`kpWhittakerCharacter_eq_comp`).

## Stabilizers of the cells

`kpNonOpenWitness`: for a minimal representative \(v\) other than the
inverse of the block-reversal permutation, with \(w'=s(v)\), there is
\(x\in\widetilde N\) with \(w'^{-1}xw'\in\widetilde N\) and
\(\theta(x)\ne1\), where \(\theta\) is `kpWhittakerCharacter σ D hn ψ`.
Proof: `Whittaker.nonOpenCharacterWitness`, applied to the
character \(t\mapsto\psi(nt)\) (nontrivial as \((n:F)\ne0\)), gives an
upper unipotent \(g\) conjugated by the permutation matrix into the upper
unipotent group with \(\psi(n\sum_i g_{i,i+1})\ne1\). Let \(y\) be the
lift of \(g\) and \(x=y^n\). The elements \(w'^{-1}yw'\) and the lift of
\(w^{-1}gw\) have the same projection; since the kernel of \(q\) is
central and killed by \(n\), `pow_eq_of_map_eq_of_central_kernel` shows
that their \(n\)-th powers agree, so \(w'^{-1}xw'\) is the lift of
\((w^{-1}gw)^n\) and lies in \(\widetilde N\). Finally
\(\theta(x)=\theta(y)^n=\psi(\sum_ig_{i,i+1})^n=\psi(n\sum_ig_{i,i+1})\ne1\).

`kpOpenStabilizer_eq_one`: the stabilizer
`Geometric.orbitStabilizer (kpBorel σ) (kpWhittakerSubgroup σ D hn) w'`
for \(w'\) the lift of the inverse block-reversal permutation is trivial.
Its projection lies in the linear open-cell stabilizer, which
`Whittaker.openStabilizerEquiv` identifies with a product of upper
unipotent groups of size one, hence trivial; and \(q\) is injective on
\(\widetilde N\), the image of a section.
