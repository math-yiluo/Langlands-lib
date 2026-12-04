# The stable base change fundamental lemma on unitary similitude charts

The module `Langlands.Shimura.Unitary.KottwitzSphericalFundamentalLemma` states, without
proof, the stable base change fundamental lemma for the spherical Hecke algebra (Clozel 1990,
Theorem 1.1 and Theorem 7.1; Labesse 1990, Théorème 10) and its unit case (Kottwitz 1986) for
the unitary similitude group `G` of an unramified chart at a rational prime `p` and an
unramified extension `L` of `ℚ_p` of arbitrary degree `l`. It also states the form in which
Kottwitz's point counting uses the lemma (`KottwitzTestFunctionMatchingStatement`, the
identity `StableOrbitalMatchingIdentity` for every test datum) and, as a separate
proposition, that the general lemma implies that form. The unitary group `G₀` of a chart,
compared with the group `∏_{w ∣ p} GL_n(K_w)` twisted by the involution as in Clozel's descent,
is not covered by these statements; the last section of this page explains why that case needs
its own formulation.

Nothing is proved in this module: every declaration of type `Prop` is a statement.

## The statements

All four statements quantify over the data of the Library's Kottwitz charts: number fields
`E` (totally real) and `K` (a totally imaginary quadratic extension of `E`), a `K`-algebra `A`
of finite dimension over `ℚ` with an involution of the second kind
`σ : SecondKindInvolution E K A`, natural numbers `n` and `p` with `p` prime, an unramified
chart `c : UnramifiedChart σ (rationalPrimePlace p) n` (so `c.level` is the hyperspecial
subgroup of `G(ℚ_p)` cut out by integrality in the chart), and an embedding
`θ : ℂ →+* ℚ̄_p`.

* `SimilitudeSphericalFundamentalLemma`: for every such datum, every CM section `Φ` with
  `hΦ : IsCMSection E K Φ`, every `l` and every `X : UnramifiedExtensionDatum c θ l`, every
  spherical base change `B : X.SphericalBaseChange hΦ` and every `φ` in the spherical Hecke
  algebra of `G(L)` (rational-valued functions bi-invariant under the hyperspecial subgroup
  `X.extensionSubgroup`), the functions `B.hom φ` on `G(ℚ_p)` and `φ` on `G(L)` satisfy
  `X.StableMatching (B.hom φ) φ`.
* `SimilitudeUnitFundamentalLemma`: for the same data without `Φ` and `B`,
  `X.StableMatching 1 1`, where `1` is the unit of each Hecke algebra, the characteristic
  function of the hyperspecial subgroup (`LevelHecke.LevelHeckeAlgebra` has as unit the
  indicator of its level).
* `KottwitzTestFunctionMatchingStatement`: for every datum as above, every `nfun`, every `j`,
  every test datum `D : TestDatum c θ nfun j` and every `B : SphericalBaseChange hΦ D`, the
  identity `StableOrbitalMatchingIdentity B` of
  `Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching` holds. This is instance (a) of
  the lemma: the group is the similitude group of the chart, whether the unitary group is
  split at `p` or not, and the extension is the unramified extension of `ℚ_p` of degree
  `[k_ν : ℚ_p] · j` carried by the test datum. `StableOrbitalMatchingIdentity` itself
  contains the hypotheses that `p` is unramified in `K` and that `0 < j`, and `TestDatum`
  carries the Hodge condition `hodgeConjugate`, so the statement quantifies over all `j` and
  `nfun` without loss. It is the local identity that Kottwitz 1992 uses in §5 (pp. 662–663)
  for the test function `φ_j` on `G(E_j)` and the function `f_p` obtained from it by the base
  change homomorphism (characterized there by `tr π_p(f_p) = tr(Φ^j; V(π_p))` for unramified
  `π_p`): for every semisimple `γ_p ∈ G(ℚ_p)`, `SO_{γ_p}(f_p) = Σ_δ e(δ) TO_δ(φ_j)`, the sum
  over representatives of the `σ`-conjugacy classes of `δ ∈ G(E_j)` whose norm is conjugate
  to `γ_p`, applied just before (5.2).
* `SimilitudeSphericalFundamentalLemmaImpliesKottwitz`: the implication
  `SimilitudeSphericalFundamentalLemma → KottwitzTestFunctionMatchingStatement`, at the same
  universe parameters. Its proof is packaging followed by unfolding. The fields
  `cmUnramified`, `geometric`, `extension`, `baseOpen`, `baseCompact`, `extensionOpen` and
  `extensionCompact` of a test datum `D` form an `UnramifiedExtensionDatum` of degree
  `localDegree p θ nfun * j`, and the four fields `baseIwasawa`, `extensionIwasawa`, `hom`
  and `satake_eq` of a `SphericalBaseChange hΦ D` form a spherical base change of that datum.
  After this packaging, `StableOrbitalMatchingIdentity B` is definitionally the implication
  from "`p` is unramified in `K`" and "`0 < j`" to the matching
  `StableMatching (B.hom D.phi) D.phi` for that datum. In particular
  `CentralizerTangentVolume.AssociatedTwistedHaar` for `D` and `AssociatedExtensionHaar` for the
  packaged datum unfold to the same instance of `IsAssociatedHaar`, so no comparison of
  normalizations is needed; the equivalence is closed by `Iff.rfl` once the two packaging
  definitions are written. The implication is stated so that the form used by Kottwitz's
  point counting is recorded as a consequence of the general lemma.

The unit case is the case `φ = 1` of the general statement as soon as a spherical base change
`B` exists, because `B.hom` is a homomorphism of algebras and sends `1` to `1`. The existence
of `B` (the Satake isomorphism over both fields and the norm map on cocharacters) is not
asserted by either statement, which is why the unit case is stated on its own.

## The definitions

`UnramifiedExtensionDatum c θ l` is the part of `TestDatum` that does not depend on Kottwitz's
cocharacter: the hypothesis that `p` is unramified in `K`, an identification of the chart over
`ℚ̄_p` (`GeometricChart c θ`), an unramified extension `L` of `ℚ_p` of degree `l` with its
arithmetic Frobenius (`FrobeniusExtension p l`), and the facts that the hyperspecial subgroups
`c.level ⊆ G(ℚ_p)` and `integralLevel ⊆ G(L)` (integral matrices in the geometric chart)
are open and compact. On it:

* `ExtensionPoints` is `G(L)` and `extensionSubgroup` its hyperspecial subgroup;
* `twist` is the arithmetic Frobenius `τ` acting on `G(L)` through the coefficients, and
  `norm δ = δ τ(δ) ⋯ τ^{l-1}(δ)` is the ordered norm (Kottwitz 1986, p. 237);
* `IsNormOf γ δ`: the norm of `δ` is conjugate to `γ` in `G(ℚ̄_p)`; since the derived group
  of the similitude group (the special unitary group) is simply connected, this is Kottwitz's
  norm, and conjugacy over `ℚ̄_p` is stable conjugacy (Kottwitz 1986, pp. 237–238);
* `extensionAlgebra` and `extensionFrobenius` make `L` an algebra over the chart's base field
  `BaseField p` and Frobenius an automorphism over it; the centralizer models of twisted
  centralizers are taken over `L` with this automorphism, as in `StableOrbitalMatchingIdentity`.

`CentralizerTangentVolume.IsAssociatedHaar` generalizes the normalization used by
`CentralizerTangentVolume.AssociatedOrdinaryHaar` and `AssociatedTwistedHaar` (module
`Langlands.Shimura.Unitary.KottwitzOrbitalCentralizer`) from the test datum's extension to an
arbitrary coefficient field `S`: a Haar measure on the (twisted) centralizer of `x` is
associated with the reference volume `V` at `γ` when, for some conjugation `g` over `ℚ̄_p`
taking the element `y` attached to `x` to `γ`, a tangent basis of the centralizer of `x`
carried to `ℚ̄_p` and conjugated by `g` differs from the reference basis by a matrix of
determinant one, and small Cayley boxes in that basis have the reference masses
`V.scale · p^{-m · dim}`. This is the transport of Haar measures between inner forms by
invariant top-degree differential forms (Kottwitz 1983, p. 290), which Clozel 1990, §7,
pp. 297–298, uses as "associated Haar measures" on the ordinary and twisted centralizers in
stable base change. `AssociatedExtensionHaar` is this normalization for the twisted
centralizer of `x ∈ G(L)` with `y` the norm of `x`.

`UnramifiedExtensionDatum.SphericalBaseChange` is `SphericalBaseChange` of
`Langlands.Shimura.Unitary.KottwitzSphericalBaseChange` with the degree `l` of the datum in
place of `[k_ν : ℚ_p] · j`: an algebra homomorphism `hom` from the Hecke algebra of `G(L)` to
that of `G(ℚ_p)` whose normalized Satake transforms satisfy
`S(hom φ) = (S φ).mapDomain (normCochar n (frobeniusCMPerm hΦ θ) l)`. Here
`normCochar n G l a = Σ_{r < l} (G^r)^* a` is the sum of the pullbacks of a cocharacter `a`
along the first `l` powers `G^0, …, G^{l-1}` of the Frobenius permutation
`G = frobeniusCMPerm hΦ θ`; it is the transpose of the norm `t̂ ↦ t̂ · G(t̂) ⋯ G^{l-1}(t̂)` on
the dual torus (module `Langlands.Shimura.Unitary.KottwitzDualTorus`). Since the `l`th power of
`t̂ ⋊ Frobenius` is `N(t̂) ⋊ Frobenius^l`, the norm sends the unramified parameter of a
representation of `G(ℚ_p)` to its restriction to the unramified extension of degree `l`, and
pushing Satake transforms forward by `normCochar` is the dual of that restriction. This is the
base change homomorphism `b` of Kottwitz 1986, p. 237, and Clozel 1990, p. 255, characterized
dually: Kottwitz characterizes `b` by `tr π_φ(b f) = tr π_ψ(f)` for unramified parameters `φ`
of `G(ℚ_p)` and their restrictions `ψ`.

`UnramifiedExtensionDatum.StableMatching f φ` is the matching of Kottwitz 1986, p. 239 and
Clozel 1990, (7.3) on p. 298, in the form of the conclusion of
`StableOrbitalMatchingIdentity`: at every semisimple `γ ∈ G(ℚ_p)`, representatives of the
conjugacy classes in the stable class of `γ` and of the `τ`-twisted classes in `G(L)` whose
norm is stably conjugate to `γ` exist; for Haar measures giving the hyperspecial subgroups mass
one, centralizer measures associated with a common reference volume at `γ`, and Kottwitz signs
`e(G_{γ'})`, `e(I_{δ'τ})` computed from connected reductive models of the centralizers and a
common quasi-split inner form (`centralizerSign`), the orbital integrals converge, the stable
orbital integral of `f` equals the stable twisted orbital integral of `φ`, and the former
vanishes when `γ` is not a norm.

## Regular and non-regular elements

The statements cover every semisimple `γ`, because `StableOrbitalMatchingIdentity` does and
Kottwitz's point counting needs all of them (Kottwitz 1992, p. 662: "for every semisimple
`γ_p`"). In the sources:

* the unit case at every semisimple `γ` is Kottwitz 1986, main result stated on p. 239;
* Clozel 1990, Theorem 1.1 (p. 256) is the case of the whole Hecke algebra at regular elements:
  (i) for `δ` whose norm is a regular stable class, (ii) the vanishing at regular `γ` that are
  not norms. Clozel's proof of (ii) (pp. 294–295) is global and incorrect (Labesse 1999, remark
  after Proposition 3.7.2, p. 91); Labesse 1999, Proposition 3.7.2 (p. 91) proves the vanishing
  at every semisimple non-norm by a local argument (Haines 2009, §5.2);
* Clozel 1990, §7 (from p. 297), Theorem 7.1 (p. 298) extends it to all semisimple stable
  classes, through Proposition 7.2 (p. 298): functions with matching stable regular orbital
  integrals have matching stable semisimple orbital integrals (Shalika germs of twisted orbital
  integrals and Kottwitz's argument for inner forms);
* Labesse 1990, Théorème 10 (p. 528) states the lemma for all semisimple elements; its proof
  (pp. 528–529) reaches the regular case and then refers to Clozel 1990, §7.

## Sources

* L. Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), 255–302:
  setting and norm, pp. 255–256; Theorem 1.1, p. 256; plan of proof, pp. 256–257; reductions,
  §6.1, pp. 282–285 (central enlargement, §6.1(b), pp. 282–284; functions invariant under the
  centre and the adjoint group, §6.1(c)–(d), pp. 284–285); stabilization of the elliptic regular
  terms, §6.2, pp. 285–291 (Assumption 6.1, p. 285; Lemma 6.5, p. 289; (6.20)–(6.22) and
  Assumptions 6.6, p. 291); proof of Theorem 1.1, §6.3, pp. 291–297 (globalization, pp. 292–293;
  the conditions on the test functions, with associated functions near strongly regular
  elements, pp. 293–294; (6.23), p. 294; the extraction, p. 295); §7, pp. 297–301, with
  associated measures on p. 297, (7.1)–(7.3), Theorem 7.1 and Proposition 7.2 on p. 298 and the
  germ argument on pp. 298–301.
* J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement de base
  stable*, Duke Math. J. 61 (1990), 519–530: the standing assumption that the derived group is
  simply connected and the elementary functions, p. 520; Lemmas 1 and 2 and Proposition 3, pp.
  521–522; Propositions 4 and 5, pp. 522–523; Proposition 6, p. 524; Propositions 7 and 8, pp.
  524–526, with groups of adjoint type (`G(F) → G_ad(F)` surjective) defined on p. 525;
  Propositions 7′, 9 and 9′, pp. 527–528; Théorème 10 and its proof, pp. 528–529.
* R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Math. 60 (1986),
  237–250: the homomorphism `b`, norms, stable (twisted) orbital integrals and matching, pp.
  237–239; the main result, p. 239; §1, the matching for characteristic functions of open
  bounded subgroups satisfying Kottwitz's conditions (a)–(c), pp. 239–244 (the orbit sums on p.
  240, the correspondence `γ ↔ δ` on pp. 241–242), under the standing assumption that the
  derived group is simply connected (p. 239); §4, groups whose derived group is not simply
  connected, through an adapted z-extension, integration over its centre and the norm on the
  centre, pp. 249–250.
* R. E. Kottwitz, *Sign changes in harmonic analysis on reductive groups*, Trans. Amer. Math.
  Soc. 278 (1983), 289–297: the sign `e(G)`, p. 289; transport of Haar measures between inner
  forms by invariant top-degree differential forms, p. 290; the proof of the formula for the
  sign through ranks at non-archimedean places, pp. 296–297.
* R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
  Invent. Math. 108 (1992), 653–665: §5, pp. 662–663, the test function `φ_j`, its base change
  `f_p` and the signed local identity used before (5.2), the consumer of
  `KottwitzTestFunctionMatchingStatement`.
* J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Ann. of Math. Stud. 120 (1989), Chapter 1, §4: the proof for `GL_n` that Clozel 1990
  follows, with the split auxiliary pair `f₁ ⊗ ⋯ ⊗ f₁`, `f₁ ∗ ⋯ ∗ f₁` on p. 43; Chapter 1, §5,
  pp. 48–50: at split places, twisted orbital integrals of tensor products are orbital integrals
  of convolutions.
* T. J. Haines, *The base change fundamental lemma for central elements in parahoric Hecke
  algebras*, Duke Math. J. 149 (2009), 569–643, cited in the author's version arXiv:0808.3426v3
  (whose page numbers are those of the PDF): stable twisted orbital integrals with the factors
  `a(δ)`, (5.1.2), p. 30; the passage between a group with induced central torus and its adjoint
  group, Lemmas 5.3.1–5.3.3, pp. 30–33 (the subgroup `(1 − θ)Z(E)` that p. 30 calls compact is
  not compact in general; see stage 4 of the plan); the summary of the reductions to adjoint
  groups and strongly regular elliptic elements, §5.4, pp. 33–34; the global argument for
  adjoint groups and the place of the stabilizing functions, introduction, p. 5, and §8.1, pp.
  44–45 with footnote 5 on p. 44, including the split pairs of conditions (c) and (f) on p. 45;
  Kottwitz functions, §8.2, pp. 45–46, with Proposition 8.2.1 on p. 46; Proposition 8.3.1 and
  Remark 8.3.2, p. 46, and the extraction of the matching, pp. 46–47; the vanishing of the
  `κ`-terms, §8.4, pp. 47–48, with (8.4.3) on p. 47 and Lemma 8.4.1 on p. 48; the local
  vanishing at non-norms after Labesse, §5.2, p. 30.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999): the
  norm criterion for elliptic elements in abelianized cohomology, Proposition 2.5.3, pp. 61–62;
  the vanishing at non-norms, Lemma 3.7.1 and Proposition 3.7.2, pp. 90–91, with the remark
  after Proposition 3.7.2 (p. 91) on the global argument of Clozel 1990 and Labesse 1990; §3.9,
  pp. 92–95: Kottwitz functions (for groups with anisotropic centre, Euler–Poincaré functions
  and their twisted analogues, the Lefschetz functions, pp. 92–93; for groups with a split
  central torus, whose Steinberg pseudo-coefficients are not compactly supported, functions with
  a height cutoff, p. 93); Proposition 3.9.1, p. 93 (they are strongly cuspidal and stabilizing,
  with the value of their orbital integrals for the Euler–Poincaré measure); generalized
  Kottwitz functions and Proposition 3.9.2, pp. 94–95 (association of the twisted and the
  untwisted ones).

## Plan of the proof

The proof in the sources has five stages.

1. **The unit case** (Kottwitz 1986, §1, pp. 239–244). Let `L` be the completion of the
   maximal unramified extension, `σ` its Frobenius over `F`, and `K_L ⊆ G(L)` an open bounded
   subgroup with (a) `σ(K_L) = K_L`, (b) `k ↦ k⁻¹ σ(k)` surjective on `K_L`, (c)
   `k ↦ k⁻¹ σ^l(k)` surjective on `K_L` (for the stabilizer of a hyperspecial point, (b) and
   (c) follow from Greenberg's theorem, the special fibre of the integral model being
   connected; p. 240). Put `K = G(F) ∩ K_L`, `K_E = G(E) ∩ K_L`, `X = G(F)/K`,
   `X_E = G(E)/K_E`, `X_L = G(L)/K_L`; by (b) and (c) the fixed points of `σ` and `σ^l` on
   `X_L` are `X` and `X_E`. With Haar measures giving `K` and `K_E` volume one and `f`,
   `f_E` their characteristic functions, Kottwitz computes (p. 240)
   `O_{δθ}(f_E) = Σ_x vol(I_{δθ}(F)_x)⁻¹`, the sum over representatives `x` of the orbits of
   the twisted centralizer `I_{δθ}(F)` on the set `X_E^{δθ}` of fixed points of `δθ`, each
   orbit weighted by the inverse volume of its stabilizer; in the same way
   `O_γ(f) = Σ_x vol(G_γ(F)_x)⁻¹` over the orbits of `G_γ(F)` on `X^γ`. He then defines a
   correspondence `γ ↔ δ` through an element `c ∈ G(L)` (conditions (A), (B), pp. 241–242):
   `x ↦ c x` is a bijection `X^γ → X_E^{δθ}`, equivariant for the isomorphism
   `G_γ(F) ≅ I_{δθ}(F)`, `g ↦ c g c⁻¹`, so `O_γ(f) = O_{δθ}(f_E)` for compatible measures. The
   Theorem on p. 243 says that the correspondence is a bijection between the classes with
   nonzero orbital integrals, with `γ = Nδ`; pp. 243–244 check that `c⁻¹(·)c` comes from an
   `F`-isomorphism of the centralizers differing from the canonical inner twist by an inner
   automorphism, so the measures are compatible and `e(G_γ) = e(I_{δθ})`; the Corollary
   (p. 244) is the matching of `f` and `f_E`. The argument works for every `K_L` satisfying
   (a)–(c), which the next stage uses.
2. **Elementary functions** (Labesse 1990, §§2–5, pp. 520–528). Labesse assumes from p. 520 on
   that the derived group of `G` is simply connected; Proposition 3 uses it through the equality
   of stable conjugacy with conjugacy under `G(F̄)` (p. 521) and through Kottwitz's §1, which
   assumes it as well (Kottwitz 1986, p. 239). Propositions 8 and 9 assume in addition that `G`
   is *of adjoint type* in Labesse's sense (p. 525): the map `G(F) → G_ad(F)` is surjective. The
   group of the lemma need not be of adjoint type in this sense, and the adjoint group on which
   the global argument of stage 4 runs in general does not have simply connected derived group.
   The plan therefore carries out this stage for the central enlargement `H` of stage 4
   (reduction (iii)), which satisfies both hypotheses: its derived group is that of the group of
   the lemma, which is simply connected, and its centre `Z` is an induced torus, so that
   `H¹(F, Z) = 1` and `H(F) → H_ad(F)` is surjective. Its Levi subgroups again have simply
   connected derived group. Stage 4 carries the results to the adjoint group by integration over
   the centre. In the rest of this stage `G` is a group satisfying Labesse's hypotheses. Write
   `θ` for the generator of `Gal(E/F)` and work on the coset `G(E)θ` of the semidirect product
   `G(E) ⋊ ⟨θ⟩`: a function on `G(E)` gives a function on the coset by `φ_θ(xθ) = φ(x)` (this is
   the notation of Théorème 10), a representation `Π` of `G(E) ⋊ ⟨θ⟩` gives the distribution
   `tr Π(φ_θ) = tr(Π(φ) Π(θ))`, and twisted orbital integrals are integrals over the
   `G(E)`-conjugacy classes in the coset. The parameter is chosen on the extension side: for a
   positive cocharacter `ν` of the maximal split torus `A₀^E` of the centre of `M₀` over `E`,
   put `u = ϖ^ν` and `t = (uθ)^l = u θ(u) ⋯ θ^{l−1}(u) = ϖ^λ` with `λ = ν + θν + ⋯ + θ^{l−1}ν`,
   a positive cocharacter of the maximal split torus `A₀` over `F` (Labesse writes `ϖ^τ`); `M_t`
   is the Levi subgroup of the `g` with `tⁿ g t⁻ⁿ` bounded, `M_t = M_{uθ}`, and `u` commutes
   with `M_t` (p. 520). Not every positive `t` arises in this way: for split `GL₂` and `l = 2`,
   `t = (uθ)² = u²` has determinant of even valuation, so `diag(ϖ, 1)` is not of this form. With
   `K_{t,L} = M_t(L) ∩ K_L` satisfying (a)–(c), the elementary function `f_F^t` is the
   characteristic function of `G(t, K_L, F) = {k⁻¹ m t k : k ∈ K_F, m ∈ K_{t,F}}` divided by
   `vol(K_F)`, and `f_E^{uθ}` the function on the coset `G(E)θ` that is the characteristic
   function of `{k⁻¹ m uθ k : k ∈ K_E, m ∈ K_{t,E}}` divided by `vol(K_E)` (p. 520). They are
   not the characteristic functions of double cosets `K t K`. Lemma 1 (p. 521) reduces their
   orbital integrals to those of the characteristic functions of `K_{t,F}` and `K_{t,E}` on
   `M_t`, so Kottwitz's §1 on `M_t` gives Proposition 3 (pp. 521–522): `f_F^t` and `f_E^{uθ}`
   are associated at every semisimple element. Proposition 4 (p. 522) computes
   `tr π(f_F^t) = q^{2⟨λ,ρ₀⟩} ∫_{K_{t,F}} ch_π(m t) dm / vol(K_{t,F})`. The factor is the
   Jacobian `J(mt) = q^{2⟨λ,ρ₀⟩}` (for `m ∈ K_{t,F}`) of the map `M_t(F)\(G(F) × M_t(F)) → G(F)`
   induced by `(g, m) ↦ g⁻¹ m g`, where the quotient is by the relation
   `(g, m) ∼ (m₁ g, m₁ m m₁⁻¹)` for `m₁ ∈ M_t(F)`, at the points `m t` with `m ∈ K_{t,F}` where
   the computation takes place. Its twisted analogue (p. 523), for `u = ϖ^ν` and a
   representation `Π` of `G(E) ⋊ ⟨θ⟩`, is
   `tr Π(f_E^{uθ}) = q_E^{2⟨ν,ρ₀⟩} ∫_{K_{t,E}} ch_Π(m uθ) dm / vol(K_{t,E})` with `q_E = q^l`:
   the trace is an integral of the character over the part `K_{t,E} uθ` of the coset.
   Proposition 5 (p. 523) shows that for `K_t` parahoric only subquotients of unramified
   principal series contribute. Proposition 7 (pp. 524–525) gives their traces for regular `t`:
   for a subquotient `π` of the unramified principal series `I_χ` (Labesse writes `λ` for the
   character), `tr π(f_F^t) = q^{⟨λ,ρ₀⟩} Σ_{w ∈ W(π,χ)} χ^w(t)`; the exponent drops from
   `2⟨λ,ρ₀⟩` to `⟨λ,ρ₀⟩` because, by Casselman, the trace at `t` of the Jacquet module of `I_χ`
   is `q^{-⟨λ,ρ₀⟩} Σ_{w ∈ W} χ^w(t)`. Proposition 8 (p. 525, using Keys' reducibility results)
   separates the spherical subquotient from the others when `G` is of adjoint type; Proposition
   7′ (p. 527) is the twisted analogue for `tr Π(f_E^{uθ})`. So the scalar Fourier transforms of
   the elementary functions agree with those of the spherical basis except possibly on reducible
   unramified principal series, and Propositions 9 and 9′ (pp. 527–528) turn this into a
   transfer statement. `θ`-invariant representations `Π` of `G(E)` are extended to `G(E) ⋊ ⟨θ⟩`,
   the spherical ones with a vector fixed by `K_E ⋊ ⟨θ⟩`. Proposition 9 (p. 527) assumes `G` of
   adjoint type and a finite identity `Σ a(π) tr π(f_F^t) = Σ b(Π) tr Π(f_E^{uθ})`, valid for
   every `t = (uθ)^l` as above, between pairwise inequivalent irreducible representations `π` of
   `G(F)` on one side and irreducible representations `Π` of `G(E) ⋊ ⟨θ⟩` with pairwise
   inequivalent restrictions to `G(E)` on the other. It concludes
   `Σ a(π) tr π(b φ) = Σ b(Π) tr(Π(φ) Π(θ))` for every spherical `φ` on `G(E)`, that is, the
   same identity for `b φ` on `G(F)` and `φ_θ` on the coset. Proposition 9′ (p. 528) gives the
   same conclusion for `G` not of adjoint type when the coefficient functions `a` and `b` are
   constant on the orbits of the adjoint group on the set of classes of irreducible
   representations. Clozel obtains the corresponding input instead from "regular Hecke
   functions" (Clozel 1990, §§3–4), whose control uses Howe's finiteness (Clozel 1989) and its
   twisted analogue, sketched in Clozel 1990, §2.
3. **Vanishing at non-norms** (Labesse 1999, Proposition 2.5.3, pp. 61–62, Lemma 3.7.1 and
   Proposition 3.7.2, pp. 90–91; Haines 2009, §5.2, p. 30). This stage is local. Clozel (pp.
   294–295), and Labesse 1990 (p. 529) after him, deduce the vanishing at regular non-norms from
   the global comparison of stage 4, by approximating the local non-norm by a rational element.
   Labesse 1999 (remark after Proposition 3.7.2, p. 91) points out that this argument is
   incorrect: it assumes implicitly that the local non-norm is the component of a rational
   element that is a norm at every other place, which is impossible. For example, for `G = GL₂`
   and `l = 2`, an elliptic element with characteristic polynomial `X² − ϖX + ϖ` has determinant
   of valuation one, so it is not a norm, and neither is any rational element close to it at
   `v₀`; by global reciprocity the determinant of such a rational element is a local non-norm at
   some other place, where the stable orbital integrals of every function associated with a
   twisted one vanish. The plan therefore uses Labesse's local argument, as Haines does (§5.2).
   Let `H⁰_ab(F, G)` be the abelianized cohomology of `G`; for `G` with simply connected derived
   group, as for the unitary and unitary similitude groups, it is the group `D(F)` of points of
   the cocentre `D = G/G_der`, and the norms from `E` form a subgroup of finite index in it.
   * *Norm criterion* (Proposition 2.5.3, pp. 61–62): an elliptic semisimple `γ ∈ G(F)` is a
     norm if and only if its image in `H⁰_ab(F, G)` is a norm.
   * *Twisting* (Lemma 3.7.1, pp. 90–91): let `χ` be a character of `H⁰_ab(F, G)` trivial on
     norms, viewed as a character of `G(F)`. A maximal torus `T` in a Borel subgroup has `T(F)`
     mapping onto `H⁰_ab(F, G)`, and the norm of the unramified extension is surjective on the
     maximal compact subgroup of `T(F)`, so `χ` is unramified. Twisting an unramified
     representation by `χ` does not change its base change, because `χ` is trivial on norms;
     so `(b φ) χ` and `b φ` have the same Satake transform, `(b φ) χ = b φ`, and
     `(b φ)(x) = 0` wherever `χ(x) ≠ 1`.
   * *Elliptic non-norms*: if `γ` is elliptic and not a norm, some `χ` trivial on norms has
     `χ(γ) ≠ 1`. Elements stably conjugate to `γ` have the same image in `H⁰_ab(F, G)`, so
     `b φ` vanishes on all of them and on their conjugates, and every orbital integral of
     `b φ` in the stable class of `γ` is `0` (the form stated by Haines, §5.2).
   * *Other semisimple non-norms* (Proposition 3.7.2, p. 91): by the compatibility of orbital
     integrals and of traces in spherical representations with constant terms, it suffices to
     treat elements elliptic in a Levi subgroup `M`, with `b φ` replaced by its constant term,
     which is the base change of the constant term of `φ`; an element of `M(F)` that is not a
     norm in `G` is not a norm in `M`.

   This gives the vanishing clause of the statements at every semisimple non-norm, regular or
   not, without global input. What remains is the matching at norms.
4. **Global comparison and matching at regular norms** (Clozel 1990, §§6.1–6.3, pp. 282–297;
   Labesse 1990, Théorème 10 and its proof, pp. 528–529; Haines 2009, §§5.3–5.4, pp. 30–34, and
   §8, pp. 44–48). The plan carries out the global argument for adjoint groups, as Haines does
   (§5.4, step (5), and §8.1, p. 44). An adjoint group has trivial centre, so every test
   function below is compactly supported on the group itself, the trace formulas are those of
   compactly supported functions on `G*(𝔸)`, and no central characters, central averages or
   quotients by the centre enter the global comparison. Clozel instead uses functions invariant
   under the centre (p. 294); the passage between the group of the lemma and its adjoint group
   is made once, locally, in the reductions.

   *Reductions* (Clozel, §6.1, pp. 282–285, and pp. 291–292; Haines, §5.4, pp. 33–34). (i) The
   derived group of `G` is simply connected (see after stage 5), so Clozel's step (a) is not
   needed. (ii) By descent to Levi subgroups and induction on the semisimple rank it suffices to
   treat elliptic elements (Clozel, pp. 291–292; Haines, step (2)). (iii) *Central enlargement*
   (Clozel, §6.1(b), pp. 282–284): there is an unramified group `H ⊇ G` with an exact sequence
   `1 → G → H → Q → 1`, `Q` a torus, whose derived group is that of `G` and whose centre `Z` is
   connected and a product of induced tori, so that `H¹(k, Z) = 1` for every extension `k/F`.
   Clozel builds `Z` from a free `ℤ[Γ]`-module mapping onto the character group of an unramified
   maximal torus containing the centre, `Γ` the Galois group of a finite unramified extension
   splitting that torus; the plan takes a maximally split torus and for this extension an
   unramified `K/F` that contains `E` and splits `G`, so that `Z ≅ (Res_{K/F} G_m)^r`, as for
   the z-extensions adapted to `E/F` of Kottwitz 1986, §4 (p. 249) and Haines (p. 30). Stable
   conjugacy in `G(F)` and stable twisted conjugacy in `G(E)` are the same for `G` and for `H`,
   and the Hecke algebras of `G` embed in those of `H` compatibly with the Satake transforms; so
   the stable (twisted) orbital integrals on `G` of a pair of Hecke functions and those on `H`
   of the corresponding pair differ by positive constants `c` and `c'` depending only on the
   torus, and the unit case gives `c = c'` (pp. 283–284). (iv) *Adjoint group* (Clozel, §6.1(c),
   p. 284; Haines, Lemmas 5.3.1–5.3.3, pp. 30–33). Let `p : H → H_ad = H/Z`. Since
   `H¹(F, Z) = 1`, `H(F)/Z(F) = H_ad(F)`, and likewise over `E`; since `Z` is connected, Lang's
   theorem and Hensel's lemma make the map from the hyperspecial subgroup of `H` to that of
   `H_ad` surjective (p. 284). Haines states the following for centres of parahoric Hecke
   algebras; for a hyperspecial parahoric subgroup the Hecke algebra is the spherical Hecke
   algebra, which is commutative and so equal to its centre. Give `Z(E)` and `Z(F)` the Haar
   measures for which their maximal compact subgroups `Z(E)₁` and `Z(F)₁` have volume `1`; these
   subgroups lie in the hyperspecial subgroups. Because `K` contains `E`, `K ⊗_F E` is a product
   of copies of `K` permuted simply transitively by `Gal(E/F)`, so `Z(E)` and `Z(E)₁` are
   induced `Gal(E/F)`-modules and their Tate cohomology vanishes. Hence the norm `N` maps `Z(E)`
   onto `Z(F)` and `Z(E)₁` onto `Z(F)₁`, and its kernel is `(1 − θ)Z(E) = {z θ(z)⁻¹}`, whose
   maximal compact subgroup is `(1 − θ)(Z(E)₁)`. Haines (p. 30) calls `(1 − θ)Z(E)` compact and
   gives it volume `1`. It is closed but not compact in general: for `l = 2`, `K = E` and
   `Z = Res_{E/F} G_m`, `Z(E) ≅ E^× × E^×` with `θ` exchanging the two factors, and
   `(1 − θ)Z(E)` contains `(ϖ^m, ϖ^{−m})` for every integer `m`. The plan gives `(1 − θ)Z(E)`
   the Haar measure for which `(1 − θ)(Z(E)₁)` has volume `1`; it is the image of the quotient
   measure on `Z(E)/Z(F)` under `y ↦ y⁻¹θ(y)`, the measure that occurs when twisted orbital
   integrals are unfolded. Give `Z̄(E) = Z(E)/(1 − θ)Z(E)` the quotient measure. The image of
   `Z(E)₁` in `Z̄(E)` has volume `1` and `N` maps it onto `Z(F)₁`, so `N : Z̄(E) → Z(F)` is a
   measure-preserving isomorphism, as Kottwitz (p. 250) and Haines (pp. 30–31) use it. For a
   smooth character `χ` of `Z(F)`, put `f_χ(h) = ∫_{Z(F)} f(hz) χ⁻¹(z) dz` for `f` on `H(F)`,
   and define `φ_{χ∘N}` on `H(E)` in the same way by integration over `Z(E)`. The orbital
   integrals of `f_χ` at `γ` are integrals over `H_γ(F)\H(F)`, which already contains the
   quotient by `Z(F) ⊆ H_γ(F)`. The twisted orbital integrals of `φ_{χ∘N}` at `δ` are integrals
   over `Z(E) I_{δθ}(F)\H(E)`: the integrand `x ↦ φ_{χ∘N}(x⁻¹ δ θ(x))` is invariant under right
   translation by `z ∈ Z(E)`, because it multiplies the argument by `z⁻¹θ(z)`, whose norm is
   `1`. Haines' formulas (5.3.1)–(5.3.2) (p. 31) express them through the centre:
   `SO_{δθ}(φ_{χ∘N}) = ∫_{Z̄(E)} χ⁻¹(N v) SO_{vδθ}(φ) dv` and
   `SO_γ(f_χ) = ∫_{Z(F)} χ⁻¹(z) SO_{zγ}(f) dz`. Hence `φ` and `f` are associated if and only if
   `φ_{χ∘N}` and `f_χ` are for every `χ` (Lemma 5.3.1 (i)). For spherical functions only
   unramified `χ` are needed. The functions `v ↦ SO_{vδθ}(φ)` on `Z(E)` and `z ↦ SO_{zγ}(f)` on
   `Z(F)` are invariant under `(1 − θ)Z(E)` (twisted conjugation by `Z(E)`) and under `Z(E)₁`
   and `Z(F)₁` (central and contained in the hyperspecial subgroups), so through `N` both are
   finitely supported functions on the lattice `Z(F)/Z(F)₁`, and (5.3.1)–(5.3.2) at the
   unramified `χ` are their Fourier transforms. Haines' Lemma 5.3.1 (ii)–(iii) deduces this from
   compact open subgroups containing `(1 − θ)Z(E)`, which do not exist in the example above; the
   argument just given replaces it. For `χ = 1` these functions are the functions `φ̄`, `f̄` on
   `H_ad(E)` and `H_ad(F)` obtained by integration over the centre. The groups `Z(E) I_{δθ}(F)`
   and `H_γ(F)` are the preimages under `p` of the points of the identity components of the
   (twisted) centralizers of `p(δ)` and `p(γ)` in `H_ad`, so the stable (twisted) orbital
   integrals of `φ₁` and `f₁` on `H` are those of `φ̄` and `f̄` on `H_ad` ((5.3.3)–(5.3.4)). On
   `H_ad` these are the stable (twisted) orbital integrals of Haines' definition (5.1.2) (p.
   30), which weights each class `δ'` by `e(δ') a(δ')`, where
   `a(δ') = |ker(H¹(F, I°) → H¹(F, I))|` for the (twisted) centralizer `I` of `δ'` and its
   identity component `I°`, because centralizers in the adjoint group need not be connected
   (Remark after Lemma 5.3.1, pp. 31–32). Integration over the centre maps the spherical Hecke
   algebra of `H` onto that of `H_ad`, compatibly with the base change homomorphisms (Lemma
   5.3.2, p. 32). Let `π : H → D = H/H_der` be the projection to the cocentre; its restriction
   to `Z` is an isogeny, so every unramified `χ` is `η ∘ π` for an unramified character `η` of
   `D(F)`. Multiplication by `h ↦ η(N π(h))` on `H(E)` and by `η ∘ π` on `H(F)` relates the
   averages over the centre for `χ = 1` to those for `χ = (η ∘ π)⁻¹`, and commutes with base
   change ((5.3.6)–(5.3.8), p. 33). So the lemma for the spherical Hecke algebra of `H_ad`
   implies it for `H` (Lemma 5.3.3, pp. 32–33), and by (iii) for `G`. Since `H` and `G` have the
   same derived group, `H_ad` is also the adjoint group `G_ad` of `G`. Three consequences are
   used below. (α) *Unit elements.* The map `p` sends the hyperspecial subgroup of `H(F)` onto
   that of `H_ad(F)`, and that subgroup meets `Z(F)` in `Z(F)₁`; so integration over the centre
   sends the unit element of `H(F)` to that of `H_ad(F)`, for the quotient measure, and likewise
   over `E`. By (5.3.3)–(5.3.4) and the unit case for `H` (stage 1), the unit elements of the
   adjoint group are associated. This is Kottwitz's reduction for groups whose derived group is
   not simply connected (Kottwitz 1986, §4, pp. 249–250); the plan uses it for the adjoint
   groups of the globalization at its unramified places, each with its own enlargement. (β)
   *Elementary functions.* For the elementary functions `f_F^t`, `f_E^{uθ}` of `H` (stage 2),
   their images `f̄_F^t`, `f̄_E^{uθ}` under integration over the centre are compactly supported
   on `H_ad(F)` and on the coset `H_ad(E)θ`, and they are associated: `f_F^t` and `f_E^{uθ}` are
   associated by Proposition 3 for `H`, hence so are their averages for `χ = 1`, by
   (5.3.1)–(5.3.2) and the measure-preserving norm, and these have the stable (twisted) orbital
   integrals of the images, by (5.3.3)–(5.3.4). (γ) *Traces.* For an irreducible representation
   `π` of `H_ad(F)` and a function `f` on `H(F)`, `tr π(f̄) = tr (π ∘ p)(f)`, by the choice of
   the quotient measure; likewise for representations of `H_ad(E) ⋊ ⟨θ⟩` and functions on the
   coset. (v) For the adjoint group it suffices, by the local constancy of stable (twisted)
   orbital integrals on the regular elements of a torus (Clozel, p. 292), to prove the matching
   on a dense set of strongly regular elliptic norms (Haines, step (6), which makes this
   approximation in a z-extension because of the factors `a(δ')`). After stage 3 only the
   matching at norms has to be extracted from the global comparison. Until the end of the
   extraction below, `G` denotes this adjoint group `H_ad = G_ad`, which is unramified and
   quasi-split, splits over every extension that splits the group of the lemma, and carries the
   action of `θ` on `G(E)`.

   *Globalization* (Clozel, pp. 292–293; Haines, §8.1, pp. 44–45). `G` splits over an unramified
   extension `K/F` containing `E` (the compositum of `E` with an unramified splitting field of
   `G`); a splitting field alone is not enough, since it may not contain `E`, for instance when
   `G` is split and `l > 1`. Choose a totally complex number field `F*`, a cyclic extension
   `K*/F*` of degree `[K : F]` and a place `v₀` of `F*` at which `K*` has a single place, with
   an isomorphism `K*_{v₀}/F*_{v₀} ≅ K/F`; so `Gal(K*/F*)` is the decomposition group at `v₀`.
   Let `E*` be the subextension of degree `l`, so that `E*_{v₀}/F*_{v₀} ≅ E/F`. The quasi-split
   group `G*` over `F*` with `G* ×_{F*} F*_{v₀} ≅ G` exists because a quasi-split group is
   determined by the Galois action on its based root datum, here through
   `Gal(K*/F*) = Gal(K/F)`; it is adjoint and splits over `K*`, and so does
   `G̃* = Res_{E*/F*} G*`, on which `θ` acts. By Kottwitz's duality, `ker¹(F*, G*)` is dual to
   `ker¹(F*, Z(Ĝ*))`; the Galois action on `Z(Ĝ*)` factors through `Gal(K*/F*)`, which is a
   decomposition group, so this group is trivial (Clozel, p. 293; Haines, pp. 44–45). The same
   holds for `G̃*`. Replacing `F*` by a finite extension in which `v₀` splits completely, the
   local situation `(F, E/F, G)` occurs at as many places as needed. A variant of Sansuc's
   theorem (Kottwitz–Rogawski, Lemma 1) then gives density of `G*(F*)` in `∏_{v ∈ S} G*(F*_v)`
   for every finite set `S` of places avoiding one of these places, and so simultaneous weak
   approximation for `G*` and `G̃*` at `v₀` and the auxiliary places below (Clozel, p. 295;
   Haines, p. 45). By Chebotarev, choose a place `v₁ ≠ v₀` of `F*`, unramified for the data, at
   which `K*` has a single place, so that `Gal(K*_{v₁}/F*_{v₁}) = Gal(K*/F*)` (Haines, p. 44 and
   footnote 5), and two further places `v₂`, `v₃` that split completely in `E*`.

   *Test functions* (Haines, §8.1, conditions (a)–(f), p. 45; Clozel, pp. 293–294). All of them
   are compactly supported.
   * At `v₁`: Kottwitz functions (Labesse 1999, §3.9, pp. 92–95; Haines, §8.2, pp. 45–46).
     Because `G*` and `G̃*` are adjoint, their centres are trivial, and so is the maximal split
     torus of the centre of the disconnected group `G̃* ⋊ ⟨θ⟩` by which Labesse's construction
     would divide (p. 93). The Kottwitz functions are therefore Kottwitz's Euler–Poincaré
     functions on `G*(F*_{v₁})` and their twisted analogues, the Lefschetz functions, on
     `G*(E*_{v₁})` (pp. 92–93; up to sign, pseudo-coefficients of the Steinberg representation
     and of its twisted analogue); they are compactly supported, and no height cutoff is needed.
     If, for elliptic `δ`, the orbital integral is computed with the absolute value of the
     Euler–Poincaré measure on the centralizer `I_δ(F*_{v₁})`, whose centre is anisotropic, and
     the Haar measure with which the Kottwitz function is defined, then its product with the
     Kottwitz sign is `e(δ) Φ(δ, φ) = 1`, and the orbital integrals vanish at elements that are
     not elliptic (Proposition 3.9.1, p. 93, where the cutoff `α_L` is `1` here). So they vanish
     off the elliptic elements and are constant on stable classes of elliptic elements, which is
     condition (a) of Lemma 6.5 and its untwisted analogue in Assumptions 6.6. Take for `φ_{v₁}`
     a twisted Kottwitz function and `f_{v₁} = h f_ξ`, where `f` is a Kottwitz function on
     `G*(F*_{v₁})`, `ξ` the sum of the `h₀` characters of `H⁰_ab(F*_{v₁}, G*)` trivial on norms,
     `f_ξ = f ξ`, and `h` the constant of Proposition 3.9.2 (pp. 94–95), by which `φ_{v₁}` and
     `h f_ξ` are associated (Haines, Proposition 8.2.1, p. 46, with `h = h₁/h₀` and
     `h₁ = |ker(H¹(F*_{v₁}, G*) → H¹(F*_{v₁}, G̃*))|`). The value `ξ(γ)` is `h₀` when the image
     of `γ` in `H⁰_ab(F*_{v₁}, G*)` is a norm and `0` otherwise; it is the same for stably
     conjugate elements.
   * At `v₂`, where `θ` permutes the factors of `G*(E*_{v₂}) = G*(F*_{v₂})^l` cyclically (index
     them so that it acts by `(x_1, …, x_l) ↦ (x_2, …, x_l, x_1)`): fix a supercuspidal
     representation `π` of `G*(F*_{v₂})` and a matrix coefficient `u(x) = ⟨π(x) w, w⟩`, for an
     invariant inner product and `w ≠ 0`; since the centre is trivial, `u` is compactly
     supported. As in Haines' condition (c), take `φ_{v₂} = u ⊗ ⋯ ⊗ u` (`l` factors) and
     `f_{v₂} = u ∗ ⋯ ∗ u`, the `l`-fold convolution on `G*(F*_{v₂})` for the Haar measure used
     in each factor. They are associated: by the change of variables of Arthur–Clozel (Chapter
     1, §5, (5.1)–(5.2), pp. 48–49, after Langlands), the twisted orbital integral of
     `φ_1 ⊗ ⋯ ⊗ φ_l` at `δ = (δ_1, …, δ_l)` is the orbital integral of `φ_1 ∗ ⋯ ∗ φ_l` at
     `δ_1 ⋯ δ_l`, the twisted centralizer of `δ` being identified with the centralizer of
     `δ_1 ⋯ δ_l` through the first factor and the quotient measures normalized accordingly. By
     Schur orthogonality `u ∗ u = d(π)⁻¹ ⟨w, w⟩ u`, where `d(π)` is the formal degree for that
     measure, so `f_{v₂}` is a non-zero multiple of `u`. Clozel (p. 293, condition (b)) takes
     the same coefficient in every factor, and Arthur–Clozel (p. 43) take `f₁ ⊗ ⋯ ⊗ f₁` and
     `f₁ ∗ ⋯ ∗ f₁` with `f₁(1) = 1`. The (twisted) orbital integrals of `φ_{v₂}` and `f_{v₂}` do
     not vanish at (`θ`-)elliptic strongly (`θ`-)regular elements close to `1` (Haines, p. 45;
     Clozel, p. 295, for the stable orbital integrals).
   * At a finite set `S₃` of finite places containing `v₃` and not `v₁`, `v₂`: associated
     functions, `f_v` supported on strongly regular elements and `φ_v` on elements with strongly
     regular norms, elliptic ones at `v₃` (condition (d)). At the places of `S₃` that split
     completely in `E*`, `v₃` among them, the pair has moreover the form
     `φ_v = f'_v ⊗ ⋯ ⊗ f'_v`, `f_v = f'_v ∗ ⋯ ∗ f'_v` for one function `f'_v` (condition (f),
     which Haines imposes at every place that splits completely in `E*`; such pairs are
     associated by the computation recalled at `v₂`). Clozel (pp. 293–294) asks for this form
     only at his auxiliary places `v₁`, `v₂` and at the archimedean places, and allows any
     associated functions at `S₃` (his condition (c)); the plan keeps Haines' conditions, since
     it uses his Proposition 8.3.1. The functions at `S₃` are chosen in the extraction below. At
     the other finite places except `v₀`: unit elements, associated by the unit case for the
     adjoint group ((α) of the reductions; condition (e)). At the archimedean places, which
     split in `E*`: pairs `(f'_v ⊗ ⋯ ⊗ f'_v, f'_v ∗ ⋯ ∗ f'_v)` of the same form (condition (f);
     Clozel, condition (e), p. 294). At `v₀`: a pair `(φ_{v₀}, f_{v₀})`.

   *Stabilization* (Clozel, §6.2, pp. 285–291; Haines, §§8.3–8.4, pp. 46–48). By the simple
   trace formula of Deligne–Kazhdan and its twisted form, using `v₂` and `S₃`, convolution by
   these functions has image in the cuspidal spectrum, and the geometric sides contain only
   (`θ`-)elliptic strongly (`θ`-)regular terms. The terms with `κ ≠ 1` vanish by the argument of
   Clozel's Lemma 6.5 (pp. 289–290). It needs condition (a) at one finite place and the
   injectivity of `A(T/F*) → A(T/F*_{v₁})` for maximal tori `T` elliptic at that place. Clozel
   derives the injectivity from his condition (b), which concerns the cocentre and is used for
   groups with simply connected derived group, and takes Steinberg pseudo-coefficients at a
   place split in `E*` (p. 293; Labesse 1990, p. 528, follows him). For adjoint groups Haines
   defines, with `Γ = Gal(F̄*/F*)` and `Γ₁` the decomposition group at `v₁`,
   `A(T/F*) = π₀(T̂^Γ)/Im π₀(Z(Ĝ̃*)^Γ)` and `A(T/F*_{v₁})` in the same way with `Γ₁` ((8.4.3),
   p. 47); he checks, in a z-extension, that `obs(δ)` has trivial image in `π₀(Z(Ĝ̃*)^Γ)^D`, so
   that it pairs with `A(T/F*)` (pp. 47–48), and proves the injectivity at the inert place `v₁`
   (Lemma 8.4.1, p. 48): `T` is anisotropic at `v₁` and `G̃*` is semisimple, so these groups are
   finite; `G̃*` splits over `K*` and `Gal(K*_{v₁}/F*_{v₁}) = Gal(K*/F*)`, so
   `Z(Ĝ̃*)^Γ = Z(Ĝ̃*)^{Γ₁}`, and the map becomes `T̂^Γ/N(Z(Ĝ̃*)^Γ) → T̂^{Γ₁}/N(Z(Ĝ̃*)^Γ)`, `N`
   being the norm `Z(Ĝ̃*) → Z(Ĝ*) ⊆ T̂` of (8.4.2), which is injective because `T̂^Γ ⊆ T̂^{Γ₁}`.
   This is why `v₁` is inert (footnote 5, p. 44). The remaining terms take the stabilized forms
   (6.20) and (6.22), each orbital term carrying the factor `|ker¹(F*, T)|` of its centralizer
   torus `T` on both sides. Proposition 8.3.1 (Haines, p. 46, after Clozel, §6.3) follows: there
   is a constant `c ≠ 0` depending only on `(G, E/F)` (for adjoint `G`,
   `c = |Z(Ĝ)^Γ| / |Im Z(Ĝ̃)^Γ|`, Remark 8.3.2) such that `φ_{v₀}` and `f_{v₀}` are associated
   at strongly regular norms if and only if
   `tr(R(φ^{v₀} ⊗ φ_{v₀}) I_θ) = c tr r(f^{v₀} ⊗ f_{v₀})` (8.3.1) for every choice of the
   functions outside `v₀` as above. Here `r` and `R` are the actions on
   `L²_cusp(G*(F*)\G*(𝔸_{F*}))` and `L²_cusp(G*(E*)\G*(𝔸_{E*}))`, and `I_θ ψ(x) = ψ(θ⁻¹(x))`.

   *The identity (8.3.1) for `φ` and `b φ`* (Labesse, p. 529; Clozel, pp. 295–297, proves the
   corresponding identity (6.23) with regular Hecke functions instead). Here Labesse's
   elementary functions are those of the central enlargement `H` of reduction (iii), to which
   stage 2 applies, and the components at `v₀` are their images `f̄_F^t`, `f̄_E^{uθ}` under
   integration over the centre, which are compactly supported and associated ((β) of the
   reductions). So (8.3.1) holds when they are the components at `v₀`, by the "only if" part of
   Proposition 8.3.1. Labesse varies the archimedean components to separate the identity into
   identities indexed by an archimedean type `π_∞`, and then fixes the functions at all places
   other than `v₀`. The result is an identity
   `Σ a(π_{v₀}) tr π_{v₀}(f̄_F^t) = Σ b(Π_{v₀}) tr Π_{v₀}(f̄_E^{uθ})` for every parameter
   `t = (uθ)^l` of `H`, between representations of `G(F) = H_ad(F)` and of `G(E) ⋊ ⟨θ⟩`. By (γ)
   it is the identity `Σ a(π) tr (π ∘ p)(f_F^t) = Σ b(Π) tr (Π ∘ p)(f_E^{uθ})` for the
   representations `π ∘ p` of `H(F)` and `Π ∘ p` of `H(E) ⋊ ⟨θ⟩`, which remain pairwise
   inequivalent, with pairwise inequivalent restrictions to `H(E)` on the twisted side. The
   contributing representations are cuspidal automorphic representations with archimedean type
   `π_∞` and a non-zero vector fixed by one compact open subgroup of the finite adèles,
   determined by the functions outside `v₀` and, at `v₀`, the image of an Iwahori subgroup of
   `H` (Proposition 5 for `H`). So, as `u` varies, they come from one fixed finite family, which
   is the finite identity that Proposition 9 needs. Proposition 9 for `H`, which is of adjoint
   type in Labesse's sense, gives
   `Σ a(π) tr (π ∘ p)(b φ_H) = Σ b(Π) tr((Π ∘ p)(φ_H) (Π ∘ p)(θ))` for every spherical `φ_H` on
   `H(E)`; Proposition 9′ is not needed. Every spherical `φ` on `G(E)` is the image `φ̄_H` of
   such a `φ_H`, and `b φ` is then the image of `b φ_H` (Haines, Lemma 5.3.2 and (5.3.5)); so by
   (γ) the same identity holds for `b φ` and `φ_θ`, for each archimedean type. Adding the
   separated identities back together gives (8.3.1) with `(φ, b φ)` at `v₀`, for every choice of
   the functions outside `v₀` as above.

   *Extraction of the matching* (Haines, Proposition 8.3.1 and pp. 46–47; Clozel, p. 295, after
   Arthur–Clozel 1989, Chapter 1, §4; "Kazhdan's density argument" in Labesse 1990). Only the
   matching at norms is extracted; the vanishing at non-norms is stage 3, and Clozel's global
   argument for it (pp. 294–295) is not used. Let `γ_{v₀} ∈ G(F)` be strongly regular elliptic
   and the norm of `δ_{v₀} ∈ G(E)`. Approximate `δ_{v₀}` by `δ ∈ G̃*(F*) = G*(E*)` that is
   `θ`-elliptic and strongly `θ`-regular at `v₁`, `v₂` and `v₃` and close to `1` at `v₂`. Let
   `γ ∈ G*(F*)` be the norm of `δ`, which is close to `γ_{v₀}`. The norm is a stable class
   (Kottwitz 1986, p. 238), so at a place `v` the component `δ_v` determines `γ` only up to
   stable conjugacy over `F*_v`. The centralizer `T` of `γ` is a maximal torus, elliptic at
   `v₃`. Let `S₃` consist of `v₃` and the finite places other than `v₀`,
   `v₁`, `v₂` where the data ramify or `γ` is not in the hyperspecial subgroup (Clozel, p. 295).
   The functions at `S₃` are chosen as follows.
   * At a place `v ∈ S₃` that does not split completely in `E*`: associated functions supported
     near `γ` and near `δ`, with non-zero stable (twisted) orbital integrals there; they exist
     because near strongly (`θ`-)regular elements (twisted) orbital integrals are integrals over
     the fibres of a smooth map (Clozel, p. 293).
   * At a place `v ∈ S₃` that splits completely in `E*`, condition (f) asks for one function
     `f'_v` in all `l` factors. Twisted conjugation by `(g_1, …, g_l)` sends `(x_1, …, x_l)` to
     `(g_1⁻¹ x_1 g_2, …, g_l⁻¹ x_l g_1)`, so `(x_1, …, x_l)` is `θ`-conjugate to
     `(x_1 ⋯ x_l, 1, …, 1)`. So the `θ`-conjugacy classes in `G*(F*_v)^l` correspond to the
     `G*(F*_v)`-conjugacy classes of the product `x_1 ⋯ x_l` (Arthur–Clozel, Chapter 1, §5,
     pp. 48–49). Let `η_v ∈ G*(F*_v)` be the product of the coordinates of `δ_v`. It lies in
     the stable class of `γ` but need not be conjugate to `γ` in `G*(F*_v)`, so a tuple whose
     product is `γ` is in general only stably `θ`-conjugate to `δ_v`; the construction starts
     from `η_v` instead. The element `δ_v` is `θ`-conjugate to some `(y, …, y)` only when `η_v`
     is conjugate in `G*(F*_v)` to `y^l` for some `y ∈ G*(F*_v)`, and a neighbourhood of one
     point does not suffice. Let `T_v` be the centralizer of `η_v`, a maximal torus of `G*` over
     `F*_v`. An element `g ∈ G*(F̄*_v)` with `g γ g⁻¹ = η_v` gives an isomorphism
     `Ad(g) : T → T_v` over `F*_v`, since `g⁻¹ σ(g)` lies in the commutative group `T` for every
     Galois element `σ`. Choose `s ∈ T_v(F*_v)` such that the `l + 1` elements
     `η_v^k s^{(1−k)l}`, `0 ≤ k ≤ l`, are strongly regular. This is possible: for `k ≠ 1`,
     `s ↦ η_v^k s^{(1−k)l}` maps `T_v` onto `T_v` over an algebraic closure, so each condition is
     a non-empty Zariski-open condition on `T_v`, and `T_v(F*_v)` is Zariski-dense in `T_v`. Put
     `d = η_v s^{1−l}`. Then `d` and `s` commute, and `(d, s, …, s)` has product
     `d s^{l−1} = η_v`, the product of the coordinates of `δ_v`; so it is `θ`-conjugate to `δ_v`
     in `G*(F*_v)^l`, and every product of `l` elements of `{d, s}` is one of the
     `η_v^k s^{(1−k)l}`. Let `f'_v` be the characteristic function of a small compact open
     neighbourhood of `{d, s}`. Then `f'_v ⊗ ⋯ ⊗ f'_v` is non-negative and positive near
     `(d, s, …, s)`, so its twisted orbital integral at `δ_v` is positive. Twisted centralizers
     of strongly `θ`-regular elements are tori, with sign `1` and factor `a = 1`, so its stable
     twisted orbital integral at `δ_v`, a sum of non-negative terms one of which is this one, is
     positive. By the association recalled at `v₂` it equals the stable orbital integral of
     `f'_v ∗ ⋯ ∗ f'_v` at `η_v`, which is its stable orbital integral at `γ`. The support of
     `f'_v ∗ ⋯ ∗ f'_v` lies near the elements `η_v^k s^{(1−k)l}`, so it consists of strongly
     regular elements, elliptic ones at `v₃`, where `T_{v₃} ≅ T` is elliptic; the same holds for
     the norms of the elements in the support of `f'_v ⊗ ⋯ ⊗ f'_v`.

   With compact supports, the sums (6.20) and (6.22) are finite (Clozel, p. 295). Fix the
   functions at the places other than `v₃`. The torus `T_{v₃} ≅ T` is anisotropic over
   `F*_{v₃}`, since `T` is elliptic at `v₃` in an adjoint group; so `T_{v₃}(F*_{v₃})` is compact,
   and all the functions at `v₃` above are supported in one compact set; so only finitely many
   rational stable classes can contribute. Choose `s ∈ T_{v₃}(F*_{v₃})` so that no
   `η_{v₃}^k s^{(1−k)l}` with `k ≠ 1` lies in the stable class over `F*_{v₃}` of one of these
   classes other than that of `γ`, which over `F*_{v₃}` is the stable class of `η_{v₃}`; this
   excludes finitely many values of `s`, since `T_{v₃}` meets a stable class in finitely many
   points and `s ↦ s^{(1−k)l}` has finite fibres for `k ≠ 1`. Then choose the neighbourhood
   small. Stable classes of semisimple elements are closed, and a stable class of strongly
   regular elements of `G*(F*)` is determined by its stable class over `F*_{v₃}`: for strongly
   regular elements both mean conjugacy over an algebraic closure, which semisimple elements
   detect through their images in the Steinberg quotient `G*//G*`. So only the stable class of
   `γ` contributes to (6.20) and to (6.22), and since `δ` is rational with norm `γ`, this class
   indexes a term on both sides. The
   term in (6.20) is the product of the local stable twisted orbital integrals at `δ`, with
   factor at `v₀` that of `φ` at `δ` viewed in `G(E)`; the term in (6.22) is the product of the
   local stable orbital integrals at `γ`, with factor `SO_γ(b φ)` at `v₀`. Either factor at `v₀`
   may vanish, for instance when `φ = 0`. What is needed is that the product of the factors away
   from `v₀`, which are equal on the two sides because the functions are associated there, is
   non-zero. It is: at `v₂` because the stable class of `γ` over `F*_{v₂}` contains the
   product `η_{v₂}` of the coordinates of `δ_{v₂}`, which is elliptic, strongly regular and close
   to `1`, where the stable orbital integral of `f_{v₂}`, a non-zero multiple of `u`, does not
   vanish (Clozel,
   p. 295; Haines, §8.1, condition (c), p. 45); at `v₁` because `γ` is elliptic and strongly
   regular there and is a norm, so that its image in `H⁰_ab(F*_{v₁}, G*)` is a norm and
   `ξ(γ) = h₀`, and by Proposition 3.9.1 the stable orbital integral of `h f_ξ` at `γ`, for its
   measures, is `h h₀ = h₁` times the number of conjugacy classes in the stable class of `γ`,
   which is non-zero for any other choice of Haar measures as well; at the unramified places
   outside `S₃` because `γ` is integral there and the functions are unit elements, whose stable
   orbital integral at an integral regular element is a sum of positive volumes; at the places
   of `S₃` by the choices above; at the archimedean places by taking `f'_v ≥ 0` positive near
   the components of an element `θ`-conjugate to `δ_v`, such as `(η_v, 1, …, 1)` with `η_v` the
   product of the coordinates of `δ_v`. Through the
   trace formulas, (8.3.1) for these functions is the equality of the two terms, up to the
   constant `c` relating (6.20) and (6.22); dividing it by this product gives the matching at
   `δ` and `γ`. Such `δ` approximate `δ_{v₀}` arbitrarily closely, and stable (twisted) orbital
   integrals are locally constant on the regular set, so the matching holds at `δ_{v₀}` and
   `γ_{v₀}` (the continuity argument of Haines, p. 47). By the reductions above it holds for
   `H_ad`, hence for `H` and for the group of the lemma, at every regular semisimple norm.
5. **Non-regular semisimple elements** (Clozel 1990, §7, pp. 297–301; Labesse 1990, p. 529):
   Proposition 7.2 (p. 298), proved with Kottwitz's method for inner forms. By descent it
   suffices to treat elliptic `γ` (p. 299). Vanishing at semisimple non-norms is stage 3, so
   Clozel's derivation of it from the regular case through germ expansions (p. 299) is not
   needed. For `γ` the norm of `δ`, let `I` be the twisted centralizer of
   `δ`, `I₀` its quasi-split inner form, and `T₀ ⊆ I` an elliptic maximal torus. Near `δ`,
   twisted orbital integrals are ordinary orbital integrals on `I` (descent, (7.4), p. 299).
   Summing the germ expansions (7.6) over the embeddings of `T₀` gives the expansion (7.7),
   p. 300, of the stable twisted orbital integral at `tδ` for `t ∈ T₀(F)` near `1`. Its
   homogeneous part of degree `0` (Harish-Chandra's homogeneity of Shalika germs, (7.5)) is
   `(−1)^{q(I₀)} |𝒟(T₀, I)| SΦ_{φ,σ}(δ)`, where `q(I₀)` is the semisimple split rank of `I₀`
   and `𝒟(T₀, I) = ker(H¹(F, T₀) → H¹(F, I))`. The factor `|𝒟(T₀, I)|` counts the terms of
   (7.7) attached to each term of the stable twisted orbital integral (7.2), and depends only
   on `I₀` (p. 300). On the other side, by Kottwitz, the homogeneous part of degree `0` of
   the stable orbital integral of `f` at `sγ`, for `s` regular in an elliptic torus of the
   centralizer of `γ`, is `(−1)^{q(I₀)} |𝒟(T₀, I₀)| SΦ_f(γ)` (p. 301). The norm of `tδ` is
   stably conjugate to `t^l γ` (p. 300), and the regular matching gives
   `SΦ_{φ,σ}(tδ) = SΦ_f(t^l γ)` for `t` near `1`. Comparing the parts of degree `0` and
   cancelling the common non-zero factor `(−1)^{q(I₀)} |𝒟(T₀, I₀)|` gives
   `SΦ_{φ,σ}(δ) = SΦ_f(γ)`.

For the unitary similitude groups of this module the derived group (the special unitary group)
is simply connected, so Kottwitz's §1 applies to them, to the central enlargement `H` of stage 4
and to their Levi subgroups, and Labesse's §§2–5 apply to `H`. Kottwitz's §4, which passes
through an adapted z-extension and integration over its centre, is used only for the adjoint
groups of stage 4 ((α) of the reductions).

**Proposed route.** Follow Labesse 1990 for stage 2 and for the passage to spherical functions
in stage 4, Labesse 1999 for stage 3 (as Haines does), Clozel for stage 5 and for the global
comparison of stage 4, and Haines for the reduction of that comparison to adjoint groups and for
the place of the stabilizing functions. Labesse's elementary functions need Kottwitz's §1 in its
general form (which the unit case proves anyway), Casselman's results on Jacquet modules of
unramified principal series, the Langlands classification and Keys' reducibility results; they
avoid the Howe conjecture and its twisted analogue, which Clozel 1990 only sketches (§2) and
which would be a large separate development. The global part of stage 4 is the same in both
papers; the plan makes three changes to it, after Haines: it is carried out for the adjoint
group, so that the Kottwitz functions, the supercuspidal pair and the images of the elementary
functions are compactly supported and enter the simple trace formulas directly, at the price of
the local reduction (iv), of the factors `a(δ')` of disconnected centralizers, and of carrying
out Labesse's local theory, which needs a simply connected derived group and his adjoint type,
on the central enlargement `H` rather than on the adjoint group; the place `v₁` of the
stabilizing functions is inert in `K*`; and the vanishing at non-norms is taken from the local
stage 3. Its `GL_n` analogue is organized in the Library (below).

## What the Library offers

For `GL_n`:

* `Langlands.BaseChange.fundamentalLemma` (module `Langlands.BaseChange.FundamentalLemma`)
  proves `FundamentalLemmaStatement`: for unramified cyclic base change of `GL_n` and every
  element of the spherical Hecke algebra, `φ` and `b φ` are concordant (`AreConcordant`),
  that is, their orbital integrals agree at associated pairs with `γ` regular semisimple and
  the orbital integrals of `b φ` vanish at regular semisimple non-norms. It contains no
  statement at non-regular semisimple elements. At charts where the unitary group is split
  at `p` (where `G` is a product of general linear groups and a split torus), it gives the
  regular semisimple part of instance (a) once the chart, the products, the Hecke algebras,
  the base change maps and the measures are identified with those of `GL_n`; the rest of
  instance (a) there needs in addition the extension to all semisimple elements (stage 5,
  Clozel 1990, §7, for `GL_n` and the split torus).
* `Langlands.TraceFormula.FundamentalLemmaGlobalizationReduction` reduces the regular elliptic
  case to a comparison at rational norm pairs via a cyclic globalization and rational
  approximation, with a local off-norm branch:
  `Langlands.BaseChange.ellipticNonNormVanishingReduction` (module
  `Langlands.BaseChange.EllipticNonNormVanishingReduction`) proves the vanishing at regular
  elliptic non-norms from an elliptic norm criterion through the determinant, the `GL_n` case of
  stage 3. Its structure is that of stages 3 and 4 and can be followed for unitary groups.
* `Langlands.TraceFormula.RationalSphericalPointwise` (the assembly of the Hecke algebra case
  from global matching and a local twisted trace identity, after Arthur–Clozel),
  `Langlands.TraceFormula.CyclicMatchedFiniteSphericalVariation` (varying spherical factors
  at added unramified places of matched global tests) and
  `Langlands.TraceFormula.UnramifiedUnitConcordanceAtLevel` (unit concordance outside a level)
  are the `GL_n` instances of the bookkeeping of stage 4; the unitary analogue of the last
  one is the unit case of this module at almost all places.

For unitary groups:

* the charts (`UnramifiedChart`, `GeometricChart`, `integralLevel`) and `TestDatum`;
* `Langlands.Shimura.Unitary.KottwitzSphericalBaseChange`: `IwasawaExponents`,
  `satakeTransform`, `SphericalBaseChange`, with `normCochar` from
  `Langlands.Shimura.Unitary.KottwitzDualTorus`;
* `Langlands.Shimura.Unitary.KottwitzOrbitalCentralizer`: semisimplicity and stable
  conjugacy, `CentralizerModel`, `QuasiSplitCentralizer`, `centralizerSign`,
  `CentralizerTangentVolume` and Cayley boxes;
* `Langlands.Shimura.Unitary.UnitaryUnramifiedBaseChange`: for a central simple CM datum and
  a standard unramified chart at `p`, the restriction of the chart to the unitary group
  `G₀`: the hyperspecial subgroup `unitaryLevel`, the Borel subgroup `unitaryBorel` and the
  diagonal torus `unitaryTorus` of `G₀(ℚ_p)` (preimages of those of the chart), the
  unramified principal series `unitaryPrincipalSeries`, the base change Satake parameters
  `unitaryBaseChangeEigenvalues` at the places `w ∣ p` of `K`, and the relation
  `IsUnramifiedBaseChange` between an unramified representation of `G₀(ℚ_p)` and a family of
  local components of `GL_n` at the places above `p`. These are the local data at `p` of
  the unitary group `G₀` and the twisted group `∏_{w ∣ p} GL_n(K_w)` in which the lemma of
  the last section would be formulated; this module does not use them.

## Proposed decomposition into proof tasks

Sizes are rough estimates of Lean source.

1. *Lang surjectivity on hyperspecial subgroups* (conditions (b), (c) of Kottwitz §1) for
   unramified groups given by smooth reductive models with connected special fibre, from
   smoothness and connectedness of the integral models: the similitude and unitary groups of a
   chart, the central enlargement `H` of stage 4 and its Levi subgroups `M_t` (stage 2); and the
   surjectivity of `p : H → H_ad` on hyperspecial subgroups, from Lang's theorem for the
   connected kernel `Z` and Hensel's lemma. Medium (1–2k lines).
2. *Unit case in Kottwitz's generality* (Kottwitz 1986, §1) for the groups of item 1, whose
   derived groups are simply connected: the orbit formulas
   `O_{δθ}(f_E) = Σ_x vol(I_{δθ}(F)_x)⁻¹` over the orbits of `I_{δθ}(F)` on the fixed points of
   `δθ` in `G(E)/K_E`, and its analogue on `G(F)/K_F`; the correspondence `γ ↔ δ` through
   `c ∈ G(L)` and the equivariant bijection of fixed-point sets; the compatibility of measures
   and equality of signs through the `F`-isomorphism of centralizers. Depends on 1. Large (3–5k
   lines). The unit case for the adjoint groups of stage 4 is derived from it in item 6
   (Kottwitz §4).
3. *Elementary functions and their association* (Labesse §2, Lemmas 1–2 and Proposition 3) for
   the central enlargement `H` of stage 4: the functions `f_F^t`, `f_E^{uθ}` for `u = ϖ^ν` with
   `ν` positive over `E` and `t = (uθ)^l` (characteristic functions of the conjugacy saturations
   `{k⁻¹ m t k}` and `{k⁻¹ m uθ k}` divided by `vol(K_F)`, `vol(K_E)`), reduction of their
   orbital integrals to `M_t`, and Kottwitz's §1 on `M_t`. Depends on 2. Medium (2k lines).
4. *Traces of elementary functions and transfer to spherical functions* (Labesse, Propositions
   4–9 and 7′, for the central enlargement `H` of stage 4, which is of adjoint type in Labesse's
   sense, so that Proposition 9′ is not needed): Jacquet modules and Casselman's theorem,
   unramified principal series and Iwahori-fixed vectors, Langlands quotients, Keys'
   reducibility, and the passage from identities for all `f_F^t`, `f_E^{uθ}` with `t = (uθ)^l`
   to identities for `b φ`, `φ`. Large (4–6k lines), independent of 1–3.
5. *Vanishing at non-norms* (Labesse 1999, Proposition 2.5.3, Lemma 3.7.1 and
   Proposition 3.7.2; Haines §5.2): abelianized cohomology `H⁰_ab(F, G)` (here the points of
   the cocentre) and the finiteness of its quotient by norms; the norm criterion for elliptic
   elements (Proposition 2.5.3, through Proposition 2.5.2); the invariance of `b φ` under
   twists by characters trivial on norms, from the Satake isomorphism and the surjectivity of
   the norm from `E` on the maximal compact subgroup of an unramified torus; the
   compatibility of orbital integrals and of base change with constant terms, for the descent
   to Levi subgroups. Medium (2–3k lines). Independent of 1–4.
6. *Reductions to the adjoint group* (Clozel §6.1; Kottwitz §4; Haines §§5.1, 5.3–5.4): the
   central enlargement `H` with central torus induced from an unramified extension that contains
   `E` and splits `G`, and the comparison constants fixed by the unit case; the passage from
   `H_ad` to `H`: the measures on `Z(E)`, on its closed, in general non-compact, subgroup
   `(1 − θ)Z(E)` and on `Z̄(E)`, the surjectivity of the norm and the vanishing of the Tate
   cohomology of the induced modules `Z(E)` and `Z(E)₁`; the averages `f_χ`, `φ_{χ∘N}` over the
   centre and the quotient `Z(E) I_{δθ}(F)\H(E)` for the twisted orbital integrals, the formulas
   (5.3.1)–(5.3.4), the reduction to unramified `χ` by invariance under `(1 − θ)Z(E)` and the
   maximal compact subgroups and Fourier analysis on `Z(F)/Z(F)₁`, the stable orbital integrals
   (5.1.2) of the adjoint group with the factors `a(δ')`, the surjection of spherical Hecke
   algebras compatible with base change (Lemma 5.3.2) and the twists by unramified characters of
   the cocentre ((5.3.6)–(5.3.8), Lemma 5.3.3); the consequences (α)–(γ) of stage 4: the unit
   case for adjoint groups, the images of the elementary functions of `H`, compactly supported
   and associated, and traces through `p`; reduction to elliptic elements by Levi descent;
   reduction to a dense set of strongly regular elliptic elements by local constancy, with the
   approximation in a z-extension. Medium to large (3–5k lines). Depends on 2 and 3.
7. *Choice of a globalization satisfying Clozel's hypotheses* (Clozel pp. 292–293; Haines §8.1):
   an unramified extension `K/F` containing `E` and splitting `G`; a totally complex number
   field `F*`, a cyclic extension `K*/F*` of degree `[K : F]` and a place `v₀` of `F*` at which
   `K*` has a single place, with `K*_{v₀}/F*_{v₀} ≅ K/F`; the subextension `E*` with
   `E*_{v₀}/F*_{v₀} ≅ E/F`; the quasi-split group `G*` over `F*` whose localization at `v₀` is
   the adjoint group of stage 4, split over `K*`, and `G̃* = Res_{E*/F*} G*`; the triviality of
   `ker¹(F*, G*)` (dual to `ker¹(F*, Z(Ĝ*))`) and of its analogue for the restriction of scalars
   from `E*`, because `Gal(K*/F*)` is a decomposition group; the local situation at further
   places after a finite extension of `F*` in which `v₀` splits completely; a place `v₁ ≠ v₀` at
   which `K*` has a single place (Chebotarev), as Lemma 8.4.1 of Haines requires; places `v₂`,
   `v₃` split completely in `E*`; weak approximation for `G*` and `G̃*` at finitely many places.
   Medium (2–3k lines). Independent. The global group here is the quasi-split adjoint group
   `G*`, not the Shimura group of Kottwitz's point counting.
8. *Kottwitz functions at the inert place* (Labesse 1999, §3.9; Haines §8.2): Euler–Poincaré
   functions on the adjoint group `G*(F*_{v₁})` and Lefschetz functions on `G*(E*_{v₁})`, built
   from the Bruhat–Tits building of these unramified groups and compactly supported because
   their centres are trivial; Kottwitz's computation of their (twisted) orbital integrals
   (Proposition 3.9.1: `e(δ) Φ(δ, φ) = 1` at elliptic `δ`, `0` elsewhere, for the absolute value
   of the Euler–Poincaré measure on the centralizer); the generalized functions `f_ξ` and the
   association of Proposition 3.9.2 with its constant `h = h₁/h₀` (Haines, Proposition 8.2.1);
   the non-vanishing of the stable orbital integral of `h f_ξ` at elliptic strongly regular
   norms. Large (3–5k lines). Independent of 1–7.
9. *Simple stable trace formula identity* for these test functions on the adjoint groups `G*`
   and `G̃*`, ordinary and twisted: the pair `(u ⊗ ⋯ ⊗ u, u ∗ ⋯ ∗ u)` at `v₂` for a
   supercuspidal representation of `G*(F*_{v₂})`, whose coefficients are compactly supported,
   the association of such split pairs, there and at the places of condition (f) (Arthur–Clozel,
   Chapter 1, §5), and Schur orthogonality; reduction to elliptic regular terms
   (Deligne–Kazhdan); `obs(δ)` and Lemma 6.2; the vanishing of the `κ ≠ 1` terms by the argument
   of Lemma 6.5 at `v₁`, with Haines' groups `A(T/F*)` of (8.4.3), the triviality of the image
   of `obs(δ)` in `π₀(Z(Ĝ̃*)^Γ)^D` (through a z-extension) and the injectivity of Lemma 8.4.1;
   the stabilized forms (6.20) and (6.22); Proposition 8.3.1 with its constant `c`. Large (5k
   lines or more); see the next section. Depends on 7 and 8.
10. *(8.3.1) for `(φ, b φ)` and extraction of the matching* (Clozel §6.3; Labesse pp. 528–529;
    Haines §8.3): the archimedean separation, the fixed finite family of contributing
    representations at `v₀`, and Proposition 9 for `H` through the images of item 6 and Lemma
    5.3.2; then the approximation argument at rational norm pairs, with the choice of the
    functions at `S₃` (near `γ` and `δ` at the places that do not split completely in `E*`, and
    at the others the functions `f'_v` built from the product `η_v` of the coordinates of `δ_v`
    and an element `s` of its centralizer, which satisfy condition (f)),
    the isolation of the stable class of `γ` at `v₃`, the non-vanishing of the local factors at
    `v₁`, at `v₂` (the stable orbital integrals of `u` at elliptic strongly regular elements
    close to `1`, such as `η_{v₂}`), at the unramified places, `S₃` and the archimedean places,
    and local
    constancy, to matching at strongly regular elliptic norms of the adjoint group. Medium (2–3k
    lines). Depends on 3, 4, 6, 8 and 9; item 6 then returns to the group of the lemma.
11. *Non-regular semisimple elements* (Clozel §7, Proposition 7.2): twisted descent, germ
    expansions and homogeneity of Shalika germs, the count `|𝒟(T₀, I)|` and its dependence
    on `I₀` only, Kottwitz's degree-zero formula on the untwisted side, and the cancellation
    of the common factor `(−1)^{q(I₀)} |𝒟(T₀, I₀)|`. Large (3–4k lines). Depends on 10 (only
    through its statement).
12. *Translation to the Library's formulation*: Kottwitz's `b` versus
    `UnramifiedExtensionDatum.SphericalBaseChange`, stable conjugacy over `ℚ̄_p`,
    `centralizerSign` versus `e(G)`, the Cayley-box normalization versus associated measures.
    Medium (1–2k lines).
13. *`SimilitudeSphericalFundamentalLemmaImpliesKottwitz`*: write the two packaging
    definitions (extension datum and spherical base change of a test datum) and close the
    implication by unfolding. Small (under 100 lines). Independent of 1–12.

## Tools beyond local harmonic analysis and the simple trace formulas

Stage 4 needs, besides the simple trace formula and its twisted form (Deligne–Kazhdan), the
stabilization of their elliptic regular terms for the chosen test functions: the comparison of
the counts of rational classes inside stable classes and Kottwitz's computation of the `κ`-terms
(Clozel 1990, §6.2, pp. 285–291, with Lemmas 6.2 and 6.5 and Assumptions 6.6; Labesse 1990, p.
528, citing Kottwitz's elliptic singular terms and Tamagawa numbers; Haines 2009, §8.4, for
adjoint groups). This is a stabilization of regular elliptic terms only, not the invariant trace
formula, the stable trace formula, or the comparison of discrete parts of Arthur and Clozel;
none of those is needed. Stage 3 needs only abelianized Galois cohomology of `G` and the Satake
isomorphism. The Kottwitz functions at `v₁` belong to local harmonic analysis on the unramified
groups `G*(F*_{v₁})` and `G*(E*_{v₁})`; their association (Labesse 1999, Proposition 3.9.2) uses
in addition abelianized Galois cohomology of these groups.

Two kinds of Hasse-principle input enter, and they are distinct. The ambient global group must
satisfy `ker¹(F*, G*) = 1` (Assumption 6.1 and Assumptions 6.6; it is used in Lemma 6.2 and in
rewriting sums over rational classes as sums over adelic classes). In the plan the ambient group
is the quasi-split adjoint globalization `G*` of stage 4 (Clozel's choice of a globalization,
applied to the adjoint group as by Haines), chosen so that this holds (Clozel, p. 293; Haines,
pp. 44–45), not the unitary similitude group of Kottwitz's point counting; so the possible
failure of the Hasse principle for similitude groups in an even number of variables does not
enter. The centralizer tori `T`, on the other hand, contribute the factors `|ker¹(F*, T)|` in
(6.20) and (6.22); these are not assumed trivial and appear identically on both sides. The
vanishing of the `κ`-terms needs in addition condition (a) of Lemma 6.5 and the injectivity of
Haines' Lemma 8.4.1 at one place, which the plan arranges at the place `v₁` inert in `K*`, with
Kottwitz functions there.

## The unitary group of Clozel's descent

Clozel's descent to the unitary group compares the unitary group `G₀` of a central simple CM
datum, at a prime `p` unramified in `K`, with the group `∏_{w ∣ p} GL_n(K_w)` of points over
`K ⊗ ℚ_p` twisted by the automorphism of order two induced by the involution of the second
kind. The statements of this module do not cover that case, and the Library's charts cannot
express it and the case treated here in one statement. There the base group `G₀` is a
restriction of scalars from `E ⊗ ℚ_p = ∏_{v ∣ p} E_v`, and the "extension" is the étale
algebra `K ⊗ ℚ_p` over `E ⊗ ℚ_p`: a product of unramified quadratic field extensions `K_w/E_v`
(at the places `v` inert in `K`) and of split algebras `E_v × E_v` (at the split places), with
the involution induced by the non-trivial automorphism of `K/E` acting on every factor at
once. This is not an unramified field extension of `ℚ_p`, and its automorphism group over
`E ⊗ ℚ_p` is in general not cyclic: over a product of two fields, a product of two quadratic
étale algebras has the involutions of the two factors as independent automorphisms, and base
change uses only the diagonal one. One statement covering both cases would therefore need:
unramified groups given by smooth reductive models over the integers of a finite étale
`ℚ_p`-algebra rather than by a chart; unramified étale algebras over such a base with a chosen
cyclic group action and a chosen generator of it (the arithmetic Frobenius of
`FrobeniusExtension` here, the diagonal involution for `G₀`) in place of `FrobeniusExtension`;
hyperspecial subgroups, Satake transforms and the norm on cocharacters for such groups; and
Kottwitz's norm map in that generality. The Library provides these only for the unitary
similitude group of a chart with an unramified field extension of `ℚ_p` (this module), and,
for `G₀`, the local objects of `UnitaryUnramifiedBaseChange` listed above, which share no
interface with the similitude case.
