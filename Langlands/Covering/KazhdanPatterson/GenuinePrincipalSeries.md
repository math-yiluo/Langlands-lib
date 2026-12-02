# The genuine principal series of a cover of GL and its Whittaker functionals

This module constructs, for a central extension of \(\mathrm{GL}_r(F)\)
by the \(n\)-th roots of unity of a nonarchimedean local field \(F\),
the genuine principal series representations of Kazhdan and Patterson,
*Metaplectic forms*, §I.1, printed pp. 57–58 (PDF pp. 24–25), and the
spaces of Whittaker functionals of §I.3, printed pp. 73–74
(PDF pp. 40–41). The construction is the one of the remark on p. 58:
induce a character of a subgroup of the torus preimage to the whole
torus preimage, inflate to the lifted Borel subgroup, and induce
(normalized) to the cover. The module defines the representations and
the functionals; it proves no statement about the dimension of the
spaces of functionals.

## Inducing a character that is genuine on central coefficients

The general construction has these hypotheses, in the names of the
Lean binders:

- `A`: a commutative group (the coefficients);
- `G`: a topological group;
- `ι : A →* G`: the coefficient map;
- `ε : FaithfulCoefficientCharacter A`: an injective character
  \(A\to\mathbb C^\times\);
- `hc : ∀ a, ι a ∈ Subgroup.center G`: the coefficients are central;
- `Ω : Subgroup G` and `hΩ : ∀ a, ι a ∈ Ω`: a subgroup containing the
  coefficients;
- `ω : Ω →* ℂˣ` and `hω : ∀ a, ω ⟨ι a, hΩ a⟩ = ε.val a`: a character
  of \(\Omega\) equal to \(\varepsilon\) on the coefficients.

No continuity of \(\omega\) is assumed.

- `characterInduction_genuine ι ε hc Ω hΩ ω hω` proves that in the
  smooth induction `(Induction.smoothInductionFunctor Ω).obj
  (Rep.of (characterRepresentation ω))` every coefficient \(\iota(a)\)
  acts by the scalar \(\varepsilon(a)\). The induced space consists of
  the functions \(f\colon G\to\mathbb C\) with
  \(f(wg)=\omega(w)f(g)\) for \(w\in\Omega\) that are invariant under
  right translation by some open subgroup, with \(G\) acting by right
  translation. Since \(\iota(a)\) is central, right translation by it
  equals left translation, which multiplies by
  \(\omega(\iota(a))=\varepsilon(a)\).
- `genuineCharacterInduction ι ε hc Ω hΩ ω hω` is this representation
  as an object of `GenuineSmoothRep ι ε`.

## The genuine principal series

The coefficients lie in the centre of the preimage of the diagonal
torus: this is the Library's `leviPreimageCoefficientInclusion_mem_center`
(module `Langlands.Covering.KazhdanPatterson.CoveredLeviCoinduction`),
applied to the shape `BlockShape.singletons r`. Its coefficient inclusion
`leviPreimageCoefficientInclusion B σ` is, for coefficients in
`rootsOfUnity n F`, the inclusion `leviCoefficientInclusion σ B` of the
genuine Levi categories by definition
(`leviPreimageCoefficientInclusion_eq_leviCoefficientInclusion`, module
`Langlands.Covering.KazhdanPatterson.CoveredLeviCentralExtension`), so
it supplies the centrality hypothesis of `genuineCharacterInduction`.

The principal series has these hypotheses, in the names of the Lean
binders:

- `F`: a nonarchimedean local field (`[Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]`);
- `r n : ℕ` and `σ : CentralTwoCocycle (GeneralLinear r F)
  (rootsOfUnity n F)`: the cover \(\widetilde G\) of
  \(G=\mathrm{GL}_r(F)\);
- `D : LocalSplitData (projection σ)`: an open local splitting, whose
  topology `D.topology` is the topology of the cover;
- `hn : (n : F) ≠ 0`;
- `ε : FaithfulCoefficientCharacter (rootsOfUnity n F)`;
- `Ω : Subgroup (leviPreimage (BlockShape.singletons r) σ)`: a subgroup
  of the preimage \(\widetilde H\) of the diagonal torus \(H\);
- `hΩ : ∀ a, leviCoefficientInclusion σ (BlockShape.singletons r) a ∈ Ω`:
  \(\Omega\) contains the coefficients;
- `ω : Ω →* ℂˣ` and `hω`: a character of \(\Omega\) equal to
  \(\varepsilon\) on the coefficients.

Definitions:

- `genuineTorusInduction σ D ε Ω hΩ ω hω`: the genuine smooth
  representation of \(\widetilde H\), with the topology induced by
  `D.topology`, obtained by `genuineCharacterInduction` from \(\Omega\).
  It is Kazhdan and Patterson's \(\pi_H(\omega')\), with their
  \(\widetilde H_*\) and \(\omega'\) being \(\Omega\) and \(\omega\).
- `kpGenuinePrincipalSeries σ D hn ε Ω hΩ ω hω`: the image of
  `genuineTorusInduction σ D ε Ω hΩ ω hω` under
  `kpNormalizedInduction σ D hn ε (BlockShape.singletons r)`, the
  normalized smooth induction from the lifted upper triangular
  parabolic `kpParabolicTriple σ D hn (BlockShape.singletons r)`
  (Levi part \(\widetilde H\), radical the canonical lift of the upper
  unipotent group). Its functions satisfy
  \(f(\tilde u\tilde hg)=\delta^{1/2}(\tilde h)\,
  \pi_H(\omega')(\tilde h)f(g)\), where \(\delta\) is the Haar modulus of
  conjugation by \(\tilde h\) on the lifted radical.

Kazhdan and Patterson take \(\widetilde H_*\) to be a maximal abelian
subgroup of \(\widetilde H\) containing their \(\widetilde H_n\widetilde Z\),
\(\omega\) a quasicharacter of \(\widetilde H_n\widetilde Z\) with
\(\omega\circ i=\varepsilon\), and \(\omega'\) a quasicharacter of
\(\widetilde H_*\) extending \(\omega\). Their \(V(\omega')\) is the
space of smooth functions with \(f(bg)=(\omega'\mu)(b)f(g)\) for
\(b\in\widetilde B_*=\widetilde H_*N^*_+\), where \(\omega'\) is extended
trivially on \(N^*_+\) and \(\mu(h)=|h^\rho|_F\),
\(\rho=\tfrac12\sum_{\alpha>0}\alpha\). On p. 58 they observe that
\(V(\omega')\) is obtained by inducing \(\omega'\) to \(\widetilde H\),
pulling back to \(\widetilde B\) and inducing \(\mu\otimes\pi_B(\omega')\)
to \(\widetilde G\); `kpGenuinePrincipalSeries` is this iterated
induction. This module does not prove the identification with the
one-step induction (transitivity of induction), nor that the
half-modulus \(\delta^{1/2}\) equals \(\mu\) on \(\widetilde H\). The
definitions here do not require \(\Omega\) to be maximal commutative,
open or of finite index, nor \(\omega\) to be continuous. When
\(\Omega\) is an open subgroup of finite index and \(\omega\) is
locally constant, every \(\omega\)-covariant function on
\(\widetilde H\) is smooth, so `genuineTorusInduction` is the algebraic
induced representation of Kazhdan and Patterson; this module does not
prove it.

Kazhdan and Patterson work with their covers
\(\widetilde G^{(c)}\) of \(\mathrm{GL}_r(F)\), for a local field
\(F\) with \(\mathrm{Card}(\mu_n(F))=n\) (§0.1, printed p. 38,
PDF p. 5, and §I.1, printed p. 57, PDF p. 24). The constructions of
this module take any central cocycle `σ` with an open local splitting
`D`. These hypotheses fix the coefficient group, the degree and the
topology, but not the extension class. For instance, for
\(F=\mathbb Q_3\) and \(r=n=2\), the trivial special-linear cocycle
(with its tautological splitting) and the quadratic Hilbert symbol
as `H` give a cocycle \(H(\det g,\det h)^{c+1}\), which is symmetric
on the torus, so the torus preimage is commutative. In the paper's
cover with parameter \(c\), the commutator formula of §0.1, printed
p. 39 (PDF p. 6), together with the twist by
\((\det g_1,\det g_2)^c\) of printed p. 41 (PDF p. 8), gives
lifts of \(\operatorname{diag}(3,1)\) and \(\operatorname{diag}(1,b)\)
the commutator \((3,b)^{1+2c}=(3,b)\), so they do not commute when
\((3,b)=-1\). The Kazhdan–Patterson case is obtained from the
following inputs.

- `[NeZero n]` and `hζ : (primitiveRoots n F).Nonempty`: a primitive
  \(n\)-th root of unity in \(F\), equivalently
  \(\mathrm{Card}(\mu_n(F))=n\). The hypothesis `hn` then holds.
- `H : Fˣ →* Fˣ →* rootsOfUnity n F`: the \(n\)-th order Hilbert
  symbol of \(F\) in the convention of Kazhdan and Patterson (§0.1,
  printed p. 38, PDF p. 5).
- `σ₀ : CentralTwoCocycle (Matrix.SpecialLinearGroup (Fin (r + 1)) F)
  (rootsOfUnity n F)`: a cocycle representing the extension of
  \(\mathrm{SL}_{r+1}(F)\) attached to that symbol, the case
  \(r+1\) of the construction of §0.1, printed pp. 38–41
  (PDF pp. 5–8). In the Steinberg convention of the Library's
  `Langlands.Covering.KazhdanPatterson.Pullback` page this is the
  special-linear extension whose Steinberg symbol is the inverse of
  `H`.
- `σ := kpPullbackCocycle σ₀ H c` (module
  `Langlands.Covering.KazhdanPatterson.Pullback`): the direct pullback
  of `σ₀` along \(g\mapsto\operatorname{diag}(g,\det(g)^{-1})\),
  multiplied by \(H(\det g,\det h)^{c+1}\). By the padding formula
  of printed p. 43 (PDF p. 10), the direct pullback with one appended
  inverse determinant has parameter \(-1\); since the twisted
  extensions of printed p. 41 (PDF p. 8) multiply the cocycle by
  \((\det g_1,\det g_2)^c\), the exponent \(c+1\) gives the
  cover with parameter \(c\). This is a comparison of extension
  classes, as on the Library's
  `Langlands.Covering.KazhdanPatterson.AdelicKPPullback` page.
- `D := nonarchimedeanKPSplitData hζ σ₀ H c S s hs` (module
  `Langlands.Covering.KazhdanPatterson.NonarchimedeanCoverTopology`),
  where `s : S →* σ₀.Extension` is a homomorphic splitting of `σ₀`
  over an open subgroup `S` of \(\mathrm{SL}_{r+1}(F)\) and
  `hs : ∀ u : S, (s u).right = u.val` says that it lifts the
  inclusion. Such an open splitting exists by Proposition 0.1.2,
  printed p. 42 (PDF p. 9); the topology of printed pp. 42–43 is the
  one it defines.

If `σ₀` and `H` are not related in this way, the cocycle
`kpPullbackCocycle σ₀ H c` need not represent a Kazhdan–Patterson
cover.

The Library's `torusCoverInducedRepresentation` (module
`Langlands.Covering.KazhdanPatterson.TorusCoverStoneVonNeumann`) is the
corresponding algebraic induction on the abstract torus cover
`TorusCover H c` of §0.3, without topology. The representations of
this module act on the actual torus preimage inside the cover of
\(\mathrm{GL}_r(F)\).

## The lifted unipotent radical

For any `F`, `r`, `n`, `σ`, `D`, `hn` as above:

- `kpParabolicRadical_projection_mem_upperUnipotent σ D hn B hx`: every
  element `x` of the radical of `kpParabolicTriple σ D hn B` projects
  into the upper unipotent group `upperUnipotent r F`. The radical is
  the image of the unipotent radical of shape `B` under the canonical
  splitting (`blockUnipotentSplitting`), which lies in the upper
  unipotent group.
- `map_projection_kpParabolicRadical_singletons σ D hn`: for the shape
  `BlockShape.singletons r` the radical maps onto `upperUnipotent r F`
  (`BlockShape.singletons_unipotentSubgroup`).

## Whittaker functionals

Here the cover is of \(\mathrm{GL}_{r+1}(F)\): `σ : CentralTwoCocycle
(GeneralLinear (r + 1) F) (rootsOfUnity n F)`, with `F`, `D`, `hn` as
above, and `ψ : UnitaryAdditiveCharacter F` a continuous nontrivial
unitary additive character.

- `kpWhittakerSubgroup σ D hn`: the radical \(N^*_+\) of the lifted
  upper triangular parabolic, that is, the canonical lift of the upper
  unipotent group.
- `kpWhittakerCharacter σ D hn ψ`: the standard generic character
  `Whittaker.standardCharacter ψ r` pulled back along the projection.
  `kpWhittakerCharacter_apply` gives its value
  \(\psi\bigl(\sum_{i=1}^{r}x_{i,i+1}\bigr)\) at \(x\), the sum taken
  over the first superdiagonal of the projected matrix.
- `kpWhittakerFunctionals σ D hn ψ ρ`, for a complex representation `ρ`
  of the cover on a vector space `V`: the space
  `Whittaker.functionals` of linear forms \(\ell\) on \(V\) with
  \(\ell(\rho(x)v)=e(x)\,\ell(v)\) for \(x\in N^*_+\), where \(e\) is
  `kpWhittakerCharacter σ D hn ψ`. `mem_kpWhittakerFunctionals`
  unfolds the membership condition. The representation `ρ` need not be
  smooth or admissible, no central character is imposed, and no
  topology is placed on \(V\) or its dual.

Kazhdan and Patterson, §I.3, printed pp. 73–74 (PDF pp. 40–41), fix a
nontrivial additive character \(\psi_0\) of \(F\) and set
\(e(n)=\psi_0(\sum_i n_{i,i+1})\), the sum over the first superdiagonal
of the \(r\times r\) matrix \(n\), that is over \(1\le i<r\) (the
printed range of summation ends at \(r\), but row \(r\) has no entry
\((r,r+1)\)); they regard \(e\) also as a character of the lift
\(N^*_+\). Their rank \(r\) is the rank \(r+1\) here. They fix a
quasicharacter \(\omega_0\) of the centre \(\widetilde Z\) of the
cover (printed p. 42, PDF p. 9) with \(\omega_0\circ i=\varepsilon\)
on \(\mu_n(F)\), and let
\((\rho_e,L_e)\) be the representation of \(\widetilde G\) by right
translation on the functions \(f\colon\widetilde G\to\mathbb C\) with
\(f(\gamma g)=(\omega_0\times e)(\gamma)f(g)\) for
\(\gamma\in\widetilde ZN^*_+\), each invariant under right translation
by some open subgroup. For an admissible representation \((\pi,V)\)
with \(\pi|_{\widetilde Z}=\omega_0\) they use the dual action
\(\langle\pi'(g)v',v\rangle=\langle v',\pi(g)^{-1}v\rangle\) on the
algebraic dual \(V'\), and \(\mathrm{Wh}(V)\) is the space of
\(\lambda\in V'\) with \(\pi'(n)\lambda=\overline{e(n)}\,\lambda\) for
\(n\in N^*_+\). Evaluating at \(v\) and replacing \(n\) by
\(n^{-1}\), this condition reads
\(\lambda(\pi(n)v)=\overline{e(n^{-1})}\,\lambda(v)=e(n)\lambda(v)\),
because \(e\) is unitary; this is the defining equation of
`kpWhittakerFunctionals`. For such \(\lambda\) the functions
\(g\mapsto\langle\lambda,\pi(g)v\rangle\) lie in \(L_e\), and
\(\mathrm{Wh}(V)\) is dual to the twisted coinvariants
\(V/\langle\pi(n)v-e(n)v\rangle\). For the principal series
\(V(\omega')\) they take \(\omega_0\) to be the restriction of their
\(\omega\) to \(\widetilde Z\) (p. 74). The space
`kpWhittakerFunctionals` is cut out by the same covariance condition,
imposed on every representation of the cover.

Kazhdan and Patterson give the dimension of the Whittaker functionals
on the principal series in Lemma I.3.2, printed p. 75 (PDF p. 42).

## Sources

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), §0.1, printed pp. 38–43 (PDF pp. 5–10), §I.1, printed pp. 57–58 (PDF pp. 24–25), and §I.3, printed pp. 73–75
(PDF pp. 40–42).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
