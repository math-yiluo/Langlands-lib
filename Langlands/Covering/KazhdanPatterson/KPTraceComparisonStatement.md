# Comparison of the trace formulas of `GL_r` and of the Kazhdan–Patterson cover

The module `Langlands.Covering.KazhdanPatterson.KPTraceComparisonStatement` states
`KPTraceComparisonStatement`, the spectral identity (20.1) of Y. Z. Flicker and D. A. Kazhdan,
*Metaplectic correspondence*, Publ. Math. IHÉS 64 (1986), 53–110: the Proposition of §20 and
the identity (20.1) (pp. 85–86), which they derive from the comparison of the simple trace
formulas of `GL_r(𝔸_K)` and of the number field Kazhdan–Patterson cover `G̃(𝔸_K)` (Corollary of
§18, p. 82). Take a cuspidal automorphic representation `π` of `GL_r(𝔸_K)` and a finite set `V`
of finite places outside which `π` is unramified and `n` is a unit. There are a nonzero constant
and a family of genuine discrete automorphic representations `π̃_i` of the cover, each lifting
`π` at the finite places outside `V`, such that for all matching test functions at the places of
`V` satisfying the conditions of Corollary 18 at two places `u₀`, `u₁`:

`∏_{v ∈ V} tr π_v(f_v) = C · ∑_i ∏_{v ∈ V} tr π̃_{i,v}(f̃_v)`.

The module also defines central averages of test functions, matching of test functions through
their central averages, and the local conditions at `u₀` and `u₁`. It does not prove the
statement. All declarations are in the namespace `Langlands.KazhdanPatterson`.

## Central averages

- `glCentralAverage μZ ω f` is the function `f_ω(g) = ∫_{Fˣ} f(z g) ω(z) dμ_Z(z)` on
  `GL_r(F)`, for a function `f`, a measure `μZ` on `Fˣ` and a character `ω : Fˣ →* ℂˣ`, where `z`
  acts through the scalar matrix `GeneralLinear.scalar z`. For a Haar measure `μZ`, `f_ω`
  transforms under the scalars by `ω⁻¹`, and if `ω` is the central character of a representation
  `π`, then `π(f) = ∫_{Z \ G} f_ω(g) π(g) dg`, so the operator `π(f)` only depends on `f_ω`.
- `centerAverage μZ ω f` is the same average `∫_Z f(z g) ω(z) dμ_Z(z)` over the center
  `Subgroup.center G` of an arbitrary group `G`, for a character `ω` of the center. It is used
  for the center `Z̃` of a local cover.

These remarks on transformation under the center are not proved in the module.

## Local conditions

Let `F` be a nonarchimedean local field (`[IsNonarchimedeanLocalField F]`).

- `AreKPCentralAverageMatching hn K H c ε μZ μZt ω f ft` says that `f` on `GL_r(F)` and `ft` on
  the twisted cover `G = (K.pointwiseMul (determinantTwist H c)).Extension` match for the
  character `ω` of `Fˣ`. Here `K` is a central `μ_n`-valued cocycle, `H` a bimultiplicative pairing
  into `μ_n`, `c : ℤ` the twisting parameter, `ε` a faithful character of `μ_n(F)`, and `μZ`, `μZt`
  measures on `Fˣ` and on the center `Z̃` of `G`. The definition: for every character `ωt` of `Z̃`
  that is genuine (`ωt` equals `ε` on the image of `μ_n(F)`) and compatible with `ω` (for every
  `z ∈ Fˣ` such that `scalarPowerLift G n z = s(zⁿ · 1)` is central, `ωt(s(zⁿ · 1)) = ω(z)`), and
  for every `x ∈ GL_r(F)` with `xⁿ` regular semisimple, the Hecke integral identity
  `KPHeckeIntegralIdentity G f_ω ft_ωt x x*` of Kazhdan and Patterson holds, where
  `f_ω = glCentralAverage μZ ω f`, `ft_ωt = centerAverage μZt ωt ft` and
  `x* = kpTwistedStarMap hn K H c x`. That identity reads
  `Δ(xⁿ) Φ(x*, ft_ωt) = Δ(x) Φ(x, f_ω)`, with the Weyl factor `Δ = kpWeylDiscriminantFactor`,
  for the orbital integrals `Φ` over the quotient of `GL_r(F)` by the centralizer of `x`
  (`orbitalIntegral` and `coverOrbitalIntegral`) and every regular right-invariant measure on
  that quotient, the same on both sides. This is the matching of Flicker and Kazhdan (§8, p. 63:
  `F(x*, f̃) = F(x, f)` whenever `x*` is regular, with `F = Δ Φ`), applied to the central
  averages.
- `IsGLSupercuspForm f`: for every block shape `B` of `r` with at least two blocks (a proper
  standard parabolic subgroup), every Haar measure `μN` on its unipotent radical
  `B.unipotentSubgroup F`, and all `x`, `y`, the integral `∫_N f(x m y) dμN(m)` vanishes. These
  are the supercusp forms of Flicker and Kazhdan (§13).
- `IsCoverSupercuspForm σ f`: the same for a function `f` on the cover defined by a central
  cocycle `σ`, with the integrals taken along every subgroup `N` of the cover that the projection
  maps injectively onto the unipotent radical of a proper standard parabolic subgroup.
- `HasVanishingNonEllipticOrbitalIntegrals f`: the orbital integral `orbitalIntegral x ν f`
  vanishes at every regular semisimple `x` that is not regular elliptic, for every regular
  right-invariant measure `ν` on the quotient by the centralizer of `x`.
- `HasVanishingNonEllipticCoverOrbitalIntegrals σ f`: the orbital integral
  `coverOrbitalIntegral σ (p δ) δ ν f` vanishes at every element `δ` of the cover over a regular
  semisimple, non-elliptic `p δ` such that `δ` commutes with `s(c)` for every `c` in the
  centralizer of `p δ` (the good elements, at which Flicker and Kazhdan define the orbital
  integral), for every regular right-invariant measure `ν` on the quotient by that centralizer.
  Here `p` is the projection and `s` the section of the cover.

## Setting of the statement

The global setting is that of `KPGlobalLiftStatement`.

- `K` is a number field with `[CompactSpace (AdeleQuotient K)]`, `n` is positive, and `K`
  contains a primitive `n`-th root of unity (`hζ`). The rank is `r = r' + 1` with `0 < r'`.
- The adelic cover `G̃(𝔸_K)` is `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`
  with parameter `c : ℤ`, the rational points are lifted by
  `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor`, and the
  premise `hcoeff` makes the local factors the covers of Kazhdan and Patterson (each `ρ v` sends
  every torus defect to the inverse of the place pairing
  `WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v`).
- The local extensions carry topologies making them topological groups, the lifted levels are
  open at almost all places, and the projections are local homeomorphisms.
- `ε` is a faithful character of `μ_n(K)`; for each finite place `v`, `e v` is a topological ring
  isomorphism from the completion `FiniteCompletion K v` to the completion
  `(HeightOneSpectrum.adicAbv K v).Completion` that is the identity on `K`.
- `ν` is a nonzero finite right-invariant measure on the automorphic quotient
  `KPAutomorphicQuotient` of the cover.

The data specific to the statement are the following. `K_v` denotes
`(HeightOneSpectrum.adicAbv K v).Completion`.

- `S : CuspidalOperatorRealization K r'` is a cuspidal automorphic representation `π` of
  `GL_r(𝔸_K)`, trivial on the split centre (`CuspidalPairPoles.IsTrivialOnSplitCentre`) and
  spherical at the infinite places (`IsCuspidalRealizationSphericalAtInfinity`).
- `V` is a finite set of finite places containing two distinct places `u₀` and `u₁`. For every
  finite place `v ∉ V`, `|n|_v = 1`, and the local action of `GL_r(𝒪_v)`
  (`FiniteAdelicGL.localIntegral K r v`) fixes a nonzero vector of `π`.
- For `v ∈ V`, `τ v` is an irreducible admissible representation of `GL_r(K_v)` which, transported
  along `e v`, is the local component of `π` at `v` (`IsCuspidalRealizationLocalComponent`); it
  has central character `ω v` (`HasScalarCharacter`), and `ω v` is trivial on `μ_n(K_v)`.
- `GL_r(K_v)` and `K_vˣ` carry their Borel σ-algebras. The twisted local cover
  `kpFinitePlaceTwistedCocycle hζ v c hc ρ` at `v ∈ V` carries a Hausdorff, locally compact,
  totally disconnected group topology (instance arguments), for which the isomorphism with the
  factor at `v` of the adelic cover
  (`WeilHilbertSymbol.kpFinitePlaceCoverEquiv` followed by the inverse of
  `kpFinitePlaceTwistedCoverEquiv`) is a homeomorphism, and its Borel σ-algebra.
- `μ v`, `μt v`, `μZ v` and `μZt v` are Haar measures on `GL_r(K_v)`, on the twisted local cover,
  on `K_vˣ` and on the center of the twisted local cover.

## The statement

There are a constant `C ≠ 0`, an index type `ι`, subspaces `Vi i : Submodule ℂ (Lp ℂ 2 ν)` and, for `i : ι` and `v ∈ V`, admissible representations `τt i v`
of the twisted local cover at `v` such that:

1. each `Vi i` is a genuine discrete automorphic representation of the cover
   (`IsKPDiscreteAutomorphicRepresentation ν hν ε`);
2. each `Vi i` lifts `π` at every finite place `v ∉ V` (`IsKPFinitePlaceGlobalLift`);
3. for `v ∈ V`, `τt i v` is irreducible and `Vi i` is `τt i v`-isotypic under right translation
   through the embedding `kpFinitePlaceTwistedAdelicEmbedding` of the local cover at `v` into the
   adelic cover (`IsKPL2RightTranslationIsotypic`), so `τt i v` is the local component of `Vi i`
   at `v`;
4. for all families of locally constant compactly supported functions
   `f v : SchwartzBruhat (GL_r(K_v))` and `ft v` on the twisted local covers (`v ∈ V`) such that
   - for every `v ∈ V`, `f v` and `ft v` match for `ω v` (`AreKPCentralAverageMatching`, with the
     local cocycle `WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ`, the pairing
     `WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v`, the parameter `c`, the character
     `kpFinitePlaceCoefficientCharacter hζ v ε hε` and the measures `μZ v`, `μZt v`),
   - `f u₀` and `ft u₀` are supercusp forms,
   - the orbital integrals of `f v` and `ft v` vanish at the regular non-elliptic elements for
     `v = u₀, u₁`, and
   - `f u₁` vanishes off the regular semisimple set, and `ft u₁` off the preimage of that set,

   the family `i ↦ ∏_{v ∈ V} tr τt i v (ft v)` is summable and
   `∏_{v ∈ V} tr τ v (f v) = C · ∑'_i ∏_{v ∈ V} tr τt i v (ft v)`, where the traces are
   `Character.distribution` for the Haar measures `μ v` and `μt v`.

The quantifiers are ordered so that `C` and the family depend on the setting, on `π`, `V`, the
local components and the measures, but not on the test functions.

## Notes on the formulation

- **Central averages.** Flicker and Kazhdan fix central characters `ω` of `GL_r` and `ω̃` of
  `G̃` related by `ω(z) = ω̃(s(zⁿ))` and match functions that transform under the centers by
  `ω⁻¹` and `ω̃⁻¹` and are compactly supported modulo the centers (§§6, 8, 10). Here the test
  functions are compactly supported, and matching is imposed on their central averages. Since
  `π(f)` only depends on the central average for the central character of `π`, the traces in the
  identity are the traces of the averaged functions.
- **All compatible genuine central characters.** The local components `π̃_{i,v}` of the family
  are not given in advance, and neither are their central characters. Matching is therefore
  required for every genuine character `ωt` of `Z̃_v` compatible with `ω v`. With a single
  character chosen existentially, the statement would have no content: a character `ωt` for
  which every orbital integral `Φ(x, f_ω)` is forced to vanish makes the left side zero for every
  matching pair, and the empty family satisfies the identity.
- **`ω v` trivial on `μ_n(K_v)`.** For `ζ ∈ μ_n(K_v)`, `s(ζⁿ · 1) = s(1) = 1`, so the
  compatibility condition forces `ω v (ζ) = 1`. If `ω v` were nontrivial on `μ_n(K_v)`, no
  compatible `ωt` would exist, every pair `(f, ft)` would match, and the identity would fail in
  general. Flicker and Kazhdan's convention `ω(z) = ω̃(s(zⁿ))` includes this condition.
- **The constant `C`.** Flicker and Kazhdan state (20.1) without a constant, for their choice of
  measures. The statement admits arbitrary Haar measures `μ v`, `μt v`, `μZ v`, `μZt v`; replacing
  any of them by a positive multiple replaces `C` by a positive multiple, independently of the
  test functions. The existential constant `C` absorbs these normalizations.
- **The family.** Flicker and Kazhdan sum over the equivalence classes of discrete series `π̃`
  with prescribed components outside `V`, with their multiplicities. Here the family is indexed by
  an arbitrary type and may repeat representations, which accounts for multiplicities. In their
  sum only finitely many terms are nonzero for given test functions (Harish-Chandra's finiteness
  theorem), but which ones depends on the test functions; the statement therefore asks for
  summability instead of a finite family.
- **Conditions at `u₀` and `u₁`.** These are the conditions of Corollary 18 at Flicker and
  Kazhdan's places `u` and `u'` (p. 82): the orbital integrals vanish at the regular non-elliptic
  elements, the component at `u'` vanishes on the singular set, and each side has a supercusp
  component. They are imposed on both sides. The condition of Flicker and Kazhdan at a third
  place `u''`, used to make the components there regular, is removed in their passage from (20.0)
  to (20.1), which is the identity stated here.
- **Finite places.** As in (20.1), `V` consists of finite places. The statement imposes no
  condition on the archimedean components of the `π̃_i`, which Flicker and Kazhdan fix through
  the correspondence at the archimedean places; a family with that extra property also satisfies
  the statement.
- **No ellipticity of `π`.** Flicker and Kazhdan apply (20.1) when the components of `π` at `u`
  and `u'` are elliptic. The statement does not assume this; when the left side vanishes for all
  admissible test functions, the empty family satisfies it.
- **Cover supercusp forms.** `IsCoverSupercuspForm` integrates along every subgroup of the cover
  lying injectively over a unipotent radical. Over a field of characteristic zero there is exactly
  one such subgroup for each radical, since the radical is generated by root subgroups isomorphic
  to the divisible group `(F, +)` and so admits no nontrivial homomorphism to `μ_n`; this remark is
  not proved in the module.
