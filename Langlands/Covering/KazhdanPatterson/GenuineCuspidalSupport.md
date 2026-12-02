# Cuspidality and association of cuspidal pairs for covers of GL

Module `Langlands.Covering.KazhdanPatterson.GenuineCuspidalSupport`,
namespace `Langlands.KazhdanPatterson`.

For a central extension of \(\mathrm{GL}_r(F)\) by the \(n\)-th roots of
unity of a nonarchimedean local field \(F\), this module defines the
ingredients of the notion of a cuspidal pair of Kaplan, Lapid and Zou,
*Classification of irreducible representations of metaplectic covers of
the general linear group over a non-archimedean local field*, §5.4,
printed p. 1070 (PDF p. 30): the lifted unipotent radicals
\(U_{\gamma,\beta}\) inside a covered standard Levi subgroup,
cuspidality as the vanishing of all proper Jacquet modules, and the
association of two cuspidal pairs by a permutation matrix. Besides the
definitions it proves the description of the image of the lifted
radical in \(\mathrm{GL}_r(F)\), and that quasicuspidality is invariant
under equivalence of representations. It states no theorem about
cuspidal supports. These definitions provide the notions used in
Kaplan, Lapid and Zou, Proposition 5.6 (printed p. 1070, PDF p. 30).

## Parameters

The module's parameters, in the names of the Lean binders, are:

- `F`: a nonarchimedean local field (`[Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]`);
- `r n : ℕ` and `σ : CentralTwoCocycle (GeneralLinear r F)
  (rootsOfUnity n F)`: the cover \(\widetilde G=\)`σ.Extension` of
  \(G=\mathrm{GL}_r(F)\), with projection
  `NormalizedTwoCocycle.Extension.projection σ`;
- `D : LocalSplitData (projection σ)`: a splitting `D.lift` of the
  projection over an open subgroup `D.base` of \(\mathrm{GL}_r(F)\),
  whose image is preserved locally under each conjugation: for every
  `x` in the cover, `x * D.lift u * x⁻¹` lies in the range of `D.lift`
  for all `u` in a neighbourhood of the identity of `D.base` (module
  `Langlands.Covering.KazhdanPatterson.LocalSplitTopology`). Its
  topology `D.topology` is the topology of the cover;
- `hn : (n : F) ≠ 0`, which gives the canonical splittings of the
  unipotent radicals.

The definitions of quasicuspidality and of the lifted radical use all
four; the association of cuspidal pairs uses `F`, `σ` and `D` only,
not `hn`.

Kaplan, Lapid and Zou, §4.1, printed p. 1061 (PDF p. 21), take
\(r,n\ge 1\), \(F\) non-archimedean with \(|\mu_n(F)|=n\), and the
cover of \(\mathrm{GL}_r(F)\) defined by their cocycle
\(\sigma^{(c)}\) with values in \(\mu_n(F)\). With these data the
module's parameters are specialized as follows: `σ` is a cocycle
representing that extension; `D` is a splitting over an open subgroup,
which defines the topology of the cover; and `hn` holds because
\(|\mu_n(F)|=n\) forces the characteristic of \(F\) not to divide
\(n\). The definitions here do not use \(|\mu_n(F)|=n\) or the
particular class of \(\sigma^{(c)}\), and apply to any `r`, `n`, `σ`, `D`
and `hn`.

A standard Levi subgroup is given by `B : BlockShape r`, an ordered
composition \(\beta=(r_1,\dots,r_k)\) of \(r\) with positive parts;
its covered Levi `leviPreimage B σ` is the full preimage
\(\widetilde G_\beta\) in the cover of the block diagonal subgroup
\(G_\beta\). A refinement of \(\beta\) is given by
`S : BlockRefinement B`, which assigns a block shape `S i` of size
\(r_i\) to each block; the refinement \(\gamma\) itself is the
concatenation `B.flatten S` (module
`Langlands.Representation.CuspidalSupport.MinimalJacquetProof`). The
standard parabolic subgroup of \(G_\beta\) that `S` defines is
`refinedParabolic F B S`, the product of the standard parabolics of
shapes `S i` in the blocks of `B.Levi F`; it is the whole group exactly
when every `S i` has a single block, that is when \(\gamma=\beta\).

## The lifted radicals \(U_{\gamma,\beta}\)

- `kpLeviRefinedRadical σ D hn B S : Subgroup (leviPreimage B σ)`: the
  radical of the covered standard parabolic `kpParabolicTriple σ D hn
  (B.flatten S)` of shape \(\gamma\), intersected with the covered
  Levi of shape \(\beta\) (by `Subgroup.subgroupOf`). The radical of
  `kpParabolicTriple` is the image of the unipotent radical
  \(U_\gamma\) under the canonical splitting
  (`blockUnipotentSplitting`).
- `mem_kpLeviRefinedRadical σ D hn B S x`: an element `x` of the
  covered Levi lies in `kpLeviRefinedRadical σ D hn B S` if and only if
  its image in the cover lies in that radical.
- `map_projection_kpLeviRefinedRadical σ D hn B S`: the image in
  \(\mathrm{GL}_r(F)\) of `kpLeviRefinedRadical σ D hn B S` is
  `(B.flatten S).unipotentSubgroup F ⊓ (B.leviEmbedding F).range`, that
  is, \(U_\gamma\cap G_\beta\). The proof takes the splitting `s`
  supplied by `blockUnipotentSplitting` (its `default` element). An
  element of the radical is a value \(s(u)\) with \(u\in U_\gamma\),
  and it projects to \(u\), so its image lies in \(U_\gamma\cap
  G_\beta\). Conversely, for \(g\in U_\gamma\cap G_\beta\), the element
  \(s(g)\) lies in the radical and projects to \(g\in G_\beta\), so it
  lies in the covered Levi.

Kaplan, Lapid and Zou, §5.1, printed p. 1068 (PDF p. 28), set
\(P_{\gamma,\beta}=P_\gamma\cap G_\beta\) for a refinement \(\gamma\)
of \(\beta\), a standard parabolic subgroup of \(G_\beta\), with
unipotent radical \(U_{\gamma,\beta}=U_\gamma\cap G_\beta\). By
(4.4), printed p. 1063 (PDF p. 23), every unipotent radical \(U\) of a
parabolic subgroup has a unique lifting \(s_U\colon U\to\widetilde G\)
when the characteristic of \(F\) does not divide \(n\), and they
identify \(U\) with its image. `kpLeviRefinedRadical σ D hn B S` is
\(U_{\gamma,\beta}\) in this sense, as a subgroup of
\(\widetilde G_\beta\): by `map_projection_kpLeviRefinedRadical` it is
a lift of \(U_\gamma\cap G_\beta\), carried by the splitting of
\(U_\gamma\).

## Quasicuspidality

- `IsKPLeviQuasicuspidal σ D hn B ρ`, for a complex representation
  `ρ : Representation ℂ (leviPreimage B σ) V` on a complex vector space
  `V`: for every refinement `S` with `refinedParabolic F B S ≠ ⊤`, the
  coinvariants `Jacquet.Coinvariants ρ (kpLeviRefinedRadical σ D hn B
  S)`, the quotient of `V` by the span of the vectors
  \(\rho(u)v-v\) for \(u\in U_{\gamma,\beta}\), form a subsingleton,
  that is, they are zero.
- `isKPLeviQuasicuspidal_iff_of_equiv σ D hn B e`: for an equivalence
  `e : ρ.Equiv ρ'` of representations of the covered Levi, on carriers
  in possibly different universes, `IsKPLeviQuasicuspidal σ D hn B ρ`
  holds if and only if `IsKPLeviQuasicuspidal σ D hn B ρ'` does. The
  proof applies `Jacquet.coinvariants_subsingleton_iff e` to each
  refinement.

Kaplan, Lapid and Zou, §5.4, printed p. 1070 (PDF p. 30), call a genuine
representation \(\pi\) of \(\widetilde G_\beta\) cuspidal if all its
matrix coefficients are compactly supported modulo the centre, or
equivalently if all its proper Jacquet modules are trivial. Their
Jacquet functor \(r_{\beta,\gamma}\) (§5.1, printed pp. 1067–1068,
PDF pp. 27–28) takes the \(U_{\gamma,\beta}\)-coinvariants and twists
them by a character of \(\widetilde G_\gamma\), so it vanishes exactly
when the coinvariants do, and its proper instances are those with
\(\gamma\ne\beta\). `IsKPLeviQuasicuspidal` is the Jacquet-module form
of their definition. The predicate requires neither smoothness,
admissibility nor genuineness of `ρ`; the matrix-coefficient
characterization is not formalized here.

The name follows the Library's linear predicate `IsLeviQuasicuspidal`
(module `Langlands.Representation.CuspidalSupport.LeviDefinitions`),
which imposes the same condition on representations of the product
Levi `B.Levi F` with the radicals `refinedUnipotent F B S`. That
module's `IsLeviCuspidal` adds admissibility, following Bernstein and
Zelevinsky, *Induced representations of reductive p-adic groups. I*,
§2.4, printed pp. 446–447 (PDF pp. 7–8), who call a representation
quasicuspidal when its proper standard Jacquet modules vanish and
cuspidal when it is moreover admissible. The definition of Kaplan,
Lapid and Zou imposes no admissibility.

## Association of cuspidal pairs

- `KPCuspidalDataAssociated σ D B C ρ ρ'`, for block shapes
  `B C : BlockShape r` and smooth complex representations
  `ρ : SmoothRep.{0, uF, uV} ℂ (leviPreimage B σ)` and
  `ρ' : SmoothRep.{0, uF, uV} ℂ (leviPreimage C σ)` of the two covered
  Levis, with the subgroup topologies coming from `D.topology` and
  carriers in the same universe `uV`, holds when there exist
  - a permutation `w : Equiv.Perm (Fin r)`,
  - an element `g : σ.Extension` with `projection σ g = permutation r F
    w`, a lift of the permutation matrix of `w`,
  - a proof `h` that for every `x : σ.Extension`, `x ∈ leviPreimage C σ`
    if and only if `g⁻¹ * x * g ∈ leviPreimage B σ`, that is,
    \(g\widetilde G_\beta g^{-1}=\widetilde G_{\beta'}\) where
    \(\beta'\) is the shape `C`, and
  - an isomorphism of smooth representations
    `(Aubert.General.conjugationFunctor g h).obj ρ ≅ ρ'`.

  `Aubert.General.conjugationFunctor g h` (module
  `Langlands.Representation.Aubert.General.Parabolic`) is the
  conjugation transport \(\sigma\mapsto{}^g\sigma\),
  \(({}^g\sigma)(x)=\sigma(g^{-1}xg)\), from smooth representations of
  \(\widetilde G_\beta\) to smooth representations of
  \(\widetilde G_{\beta'}\), on the same space. The definition does not
  require `ρ` or `ρ'` to be irreducible, quasicuspidal or genuine.

Kaplan, Lapid and Zou, §5.4, printed p. 1070 (PDF p. 30), call a
standard Levi subgroup \(G_\beta\) together with an irreducible cuspidal
representation \(\rho\) of \(\widetilde G_\beta\) a cuspidal pair, and
call two cuspidal pairs \((G_\beta,\rho)\) and \((G_{\beta'},\rho')\)
associated if there is \(w\in W_r\) with \(wG_\beta w^{-1}=G_{\beta'}\)
and \({}^w\rho\simeq\rho'\). They identify the Weyl group \(W_r\) with
the group of permutation matrices (printed p. 1063, PDF p. 23), and the
conjugation action of \(\widetilde G_r\) on itself factors through
\(G_r\) (printed p. 1062, PDF p. 22), which is how an element of \(G_r\)
acts on representations of subgroups of the cover. In their notation
\({}^yx=yxy^{-1}\) (printed p. 1043, PDF p. 3) and \(\pi^x(g)=\pi({}^xg)\)
(printed p. 1044, PDF p. 4), so \({}^w\rho=\rho^{w^{-1}}\) is the
representation \(x\mapsto\rho(w^{-1}xw)\) of
\(\widetilde G_{\beta'}=w\widetilde G_\beta w^{-1}\). This is the
object of `conjugationFunctor g h` for a lift `g` of the permutation
matrix. Since \(\widetilde G_\beta\) is a full preimage and conjugation
by `g` covers conjugation by its projection, the condition `h` is the
condition \(wG_\beta w^{-1}=G_{\beta'}\) lifted to the cover. Two lifts
of the same permutation matrix differ by a central element, so they
define the same conjugation; Kaplan and Szpruch, *A note on the
representation theory of central extensions of reductive p-adic groups*,
§3, printed p. 4369 (PDF p. 8), make the same observation for the
transport \(\pi\mapsto\pi^g\) of an arbitrary finite central cover. The
definition quantifies over lifts existentially.

The Library's linear counterparts are `ConjugatesLevi` and
`leviConjugation` in `Langlands.Representation.CuspidalSupport.LeviDefinitions`,
which conjugate the product Levi `B.Levi F` by the permutation matrix
`permutation n F w`.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group
  over a non-archimedean local field*, Represent. Theory 27 (2023),
  1041–1087, §2, printed pp. 1043–1044 (PDF pp. 3–4), §4.1, printed
  pp. 1061–1063 (PDF pp. 21–23), §5.1, printed pp. 1067–1068
  (PDF pp. 27–28), and §5.4, printed p. 1070 (PDF p. 30).
  [DOI 10.1090/ert/659](https://doi.org/10.1090/ert/659)
- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive p-adic groups. I*, Ann. Sci. École Norm. Sup. (4) 10
  (1977), 441–472, §2.4, printed pp. 446–447 (PDF pp. 7–8).
  [DOI 10.24033/asens.1333](https://doi.org/10.24033/asens.1333)
- E. Kaplan and D. Szpruch, *A note on the representation theory of
  central extensions of reductive p-adic groups*, Comm. Algebra 51
  (2023), §3, printed p. 4369 (PDF p. 8).
  [DOI 10.1080/00927872.2023.2209647](https://doi.org/10.1080/00927872.2023.2209647)
