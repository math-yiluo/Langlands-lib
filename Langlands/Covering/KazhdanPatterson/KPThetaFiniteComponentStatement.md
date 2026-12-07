# The finite local components of the exceptional representation of Kazhdan and Patterson

The module `Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement` states, at each
finite place, a consequence of Theorem II.2.1 of Kazhdan and Patterson (§II.2, p. 118):

`(π_θ, V_θ) ≅ ⊗_{ℂ[μ_n(k)], v} (π_{0,v}, V₀(ω_v))`,  `V₀(ω_v) ≅ Im(I_{w₀} : V(ω'_v) → V(^{w₀}ω'_v))`.

Here `ω` is an exceptional quasicharacter, `V_θ` is the span of the residues `θ(·, f₀)` of the
Eisenstein series, `f₀ ∈ 𝓕₀(ω)`, on which the adelic cover acts by right translation, and
`ω'_v` extends the local component `ω_v` of `ω` to a maximal abelian subgroup of the covered
torus. The module states the following consequence at a finite place `v`. Let the local cover
`G̃_v` act on `V_θ` by right translation. Then some nonzero `G̃_v`-equivariant linear map
`V₀(ω_v) → V_θ` exists, and the images of these maps span `V_θ`. The statement is the proposition
`Langlands.KazhdanPatterson.KPThetaFiniteComponentStatement`. It is not proved here.

## Setting

The global setting is that of `Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement`,
whose page describes it in detail. `K` is a number field and `n` a positive integer, with a
primitive `n`-th root of unity in `K` (`hζ`). `r` is a natural number and `c` an integer. The cover
is `D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, an extension of
`GL_r(𝔸_K)` by `μ_n(K) = rootsOfUnity n K`. Its determinant factor uses the Hilbert symbol of
Kazhdan and Patterson. Its Steinberg pushouts use the supplied kernel homomorphisms `ρ`, and the
premise `hcoeff` makes them the Hilbert-symbol pushouts of the source: each `ρ w` sends every torus
defect to the inverse of the source pairing at `w`. Under the premises `hcoeff` and `hTor`, the lift
`σ = WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor` lifts
`GL_r(K)` to the cover over the rational embedding. The local extensions carry topologies making
them topological groups, with the lifted levels open at almost all places (`hOpen`) and the
projections local homeomorphisms (`hπ`). `ε : μ_n(K) →* ℂˣ` is an injective character.

The local setting at a finite place `v` comes from
`Langlands.Covering.KazhdanPatterson.KPFinitePlaceLocalCover`. `K_v` is the completion
`(HeightOneSpectrum.adicAbv K v).Completion`, with the local-field instances made local there.
`ι_v = kpFinitePlaceCoefficientEquiv hζ v` is the isomorphism `μ_n(K) ≃ μ_n(K_v)` induced by the
completion embedding. `σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ` is the
cocycle `steinbergKPCocycle` on `GL_r(K_v)` with coefficients `μ_n(K_v)`. It is built from
`ρ (.inl v)` carried to `μ_n(K_v)`, the Hilbert symbol of Kazhdan and Patterson and the same `c`.
`WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect` derives its defect hypothesis from
`hcoeff`. So in `KPThetaFiniteComponentStatement`, which assumes `hcoeff`, `σ_v` is the local cover
of the source. `KPThetaFiniteComponentProperties` itself is formulated for arbitrary `ρ`.
`e_v = WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs` is the isomorphism from the
extension of the factor `D.localCocycle (.inl v)` to the extension of `σ_v`. It lies over the
identity of `GL_r(K_v)` and is `ι_v` on the coefficients.

From the local theory the statement uses the following:

- `LocalSplitData` (a splitting of the projection over an open subgroup of `GL_r(K_v)` whose image
  is preserved locally by each conjugation; it supplies the topology of the local cover used in
  the homeomorphism premise);
- `KPPrincipalSeriesCharacter σ_v D_v ε_v` (a maximal abelian subgroup of the covered torus
  `leviPreimage (BlockShape.singletons r) σ_v` with a continuous character restricting to `ε_v` on
  the coefficients), with `centralCharacter`, its restriction to the centre of the covered torus;
- `KPPrincipalSeriesCharacter.weylTwist` (the Weyl conjugate `^{w}ω'`);
- `kpIntertwiningSubgroup`, `kpIntertwiningBorel` and `HasKPIntertwiningIntegral` (the standard
  intertwining integral for a Haar measure on the lifted radical intersection, absolutely convergent
  at every input and point), from `KPPrincipalSeriesIntegral`;
- `kpPrincipalSeriesIntertwinerImage` (the image of an intertwining map, as a genuine smooth
  representation), from `KPExceptionalImageStatement`.

## The definitions

- `IsRightTranslationIsotypic ρ j W` is defined for a representation `ρ` of a group `G` on a complex
  vector space `V`, a homomorphism `j : G →* X` and a subspace `W` of the functions `X → ℂ`. Let
  `Hom` be the set of linear maps `T : V → (X → ℂ)` with values in `W` such that
  `T (ρ g x) = R(j g) (T x)` for all `g` and `x`, where `R(h) φ = (y ↦ φ (y h))` is
  `Whittaker.rightTranslation`. The proposition says that `Hom` contains a nonzero map and that
  `W` lies in the supremum of the ranges of the maps in `Hom`. The definition does not ask `W` to
  be stable under right translation.
- `kpFinitePlaceCoefficientCharacter hζ v ε hε` is the faithful character `ε_v = ε ∘ ι_v⁻¹` of
  `μ_n(K_v)`, with the proof of its injectivity.
- `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs` is the homomorphism
  `j_v = D.localEmbedding (.inl v) ∘ e_v⁻¹` from the extension of `σ_v` into the adelic cover. It
  is defined under `classical`, as `D.localEmbedding` needs decidable equality of places.

## The statement

`KPThetaFiniteComponentProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε` takes the topologies on
the local extensions, `hOpen` and `hπ`, a lift `σ` of the rational points over the rational
embedding (`hσ`) and the injective `ε`. Its hypotheses up to `θ` are those of
`KPExceptionalResidueProperties`, with `hA` the proof that the `n`-th roots of unity are killed by
`n`. Let `ω` be a quasicharacter of `kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter`,
real exponent `l` (`IsKPEisensteinExponent`) and `IsKPAdelicExceptionalCharacter`. Let `χ i j` be
its root characters (`IsKPRootPowerHeckeCharacter` for `i < j`) and `Λ i j` their completed
L-functions (`HeckeCharacter.IsCompletedLFunction`). Let `Eis` be equal, for exponents in the
range `IsKPEisensteinDominant`, to `kpEisensteinSeries D σ` of the flat families
(`IsFlatBorelFamily`) through the sections of `𝓕₀(ω) = kpEisensteinSections D c σ hOpen hπ hA hσ ω`.
Let `Eis` be meromorphic in `ν` on `U`. Let `θ` satisfy `IsKPExceptionalResidue D 𝓕₀(ω) Λ Eis U θ`.
Let `V_θ = Submodule.span ℂ (θ '' 𝓕₀(ω))`. The proposition then requires the following for every
finite place `v`, every `D_v : LocalSplitData (projection σ_v)` such that `e_v` is a
homeomorphism for the topology `D_v.topology`, and every `P : KPPrincipalSeriesCharacter σ_v D_v ε_v`
satisfying the following condition. For every `z` in the centre of the covered torus of `σ_v`
with `j_v z ∈ kpPowerCenterPreimage D c`, the condition is `P.centralCharacter z = ω (j_v z)`.

For such `v`, `D_v` and `P`, let `g` be an element of the local cover over the permutation matrix
of `w₀ = Fin.revPerm`, and let `μ` be a Haar measure on the lifted radical intersection
`kpIntertwiningSubgroup σ_v D_v _ g`. Let `I` be an intertwining map from the principal series of
`P` to that of `P.weylTwist hg` with `HasKPIntertwiningIntegral _ P hg μ I`. Then

`IsRightTranslationIsotypic (kpPrincipalSeriesIntertwinerImage _ I).obj.representation j_v V_θ`.

`KPThetaFiniteComponentStatement` asserts `KPThetaFiniteComponentProperties` for every `K`, `n`,
`hζ`, `r`, `c`, `hc`, `ρ`, `J`, `hJ`, `s`, `hs`, `hcoeff`, `hTor`, every choice of topologies with
`hOpen` and `hπ`, and every injective `ε`. The lift is the rational lift
`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` with its projection identity.

## Reading of the statement

- `P` is the inducing datum `ω'_v` of Kazhdan and Patterson: a maximal abelian subgroup of the
  covered torus with a character extending the local component `ω_v` of `ω`. They write
  `ω = ⊗_v ω_v` with respect to `ℂ[μ_n(k)]`, so `ω_v` is the restriction of `ω` along the local
  embedding. The condition on `P` expresses this through `j_v`.
- The condition on `P` is imposed only at the central `z` with `j_v z ∈ kpPowerCenterPreimage D c`.
  For arbitrary kernel homomorphisms the membership can fail. With trivial kernel homomorphisms,
  `K = ℚ`, `r = n = 2` and `c = -1`, the cocycle is trivial (the determinant factor has exponent
  `c + 1 = 0`), so a lift of `diag(π_v, 1)` is central in the local covered torus. In the adelic
  power-centre image the ratio of two diagonal coordinates is a square idele, whereas here it has
  odd valuation at `v`, so the image of this lift lies outside the domain of `ω`. When `ρ_v` sends each torus defect to the inverse of the source
  symbol at `v`, the guard holds for every central `z`. The torus cocycle and the description of
  the `n`-th powers by the Hilbert pairing then place the centre of the local covered torus over
  the diagonal matrices with coordinates `(δ tᵢⁿ)ᵢ`, for a scalar `δ` with `δ ^ (r - 1 + 2rc)` an
  `n`-th power (`torusScalarPowerSubgroup c n r`). Inserted at `v`, these lie in the adelic image
  `kpPowerCenterImage` that defines `kpPowerCenterPreimage D c`. The condition is then equality on
  the whole centre, as in the source. `WeilHilbertSymbol.kpNumberFieldLocalCenterToAdelic` (in
  `Langlands.Covering.KazhdanPatterson.KPAdelicLocalCenter`) establishes this inclusion, in the
  convention used here, for the local Bruhat model with coefficients `μ_n(K)`. Here the local model
  has coefficients `μ_n(K_v)`; the two models compare through the factor at `v` of the adelic
  cover, both comparisons lying over the identity of `GL_r(K_v)`. That transport is not stated in
  the Library, and the statement keeps the guard. At a central `z` where the membership failed, the
  condition would not constrain `P z`.
- `V₀(ω_v)` is the image of `I`, a genuine smooth representation of `G̃_v` with the topology
  `D_v.topology`. The requirement that `e_v` be a homeomorphism matches this topology with the
  topology of the factor at `v` of the adelic cover. The Haar measure `μ` changes `I` only by a
  positive scalar and does not change the image.
- By Theorem II.2.1, as a representation of `G̃_v`, `V_θ` is isomorphic to `V₀(ω_v)` tensored over
  `ℂ` with the restricted tensor product of the other factors. This holds because the factors are
  genuine for the same character of `μ_n`. For a fixed vector `y` of the other factors,
  `x ↦ x ⊗ y` is a `G̃_v`-equivariant map from `V₀(ω_v)`, and these maps span. This is the content
  of the Lean statement. The statement does not state the restricted tensor product, the
  multiplicity space, or the archimedean places.
- The irreducibility of `V₀(ω_v)` is not used or asserted here. It is the content of
  `KPExceptionalImageStatement` (Theorem I.2.9). Together with that statement, every nonzero map
  in `Hom` is injective, so `V_θ` is a sum of copies of `V₀(ω_v)`.

## Comparison with the sources

- Kazhdan and Patterson state Theorem II.2.1 at every place, as an isomorphism with a restricted
  tensor product. The Lean statement treats only the finite places, and only the consequence above
  at one place at a time.
- Their `V(ω'_v)` is the principal series induced from an extension `ω'_v` of `ω_v` to a maximal
  abelian subgroup. Up to isomorphism it depends only on `ω_v` (§I.1, p. 58), and so does the class of
  `V₀(ω'_v)` (§I.2, p. 73). The Lean statement
  quantifies over every such extension `P`, every lift `g` of `w₀` and every Haar measure.
- Their proof is the remark that the theorem is an immediate consequence of Theorem II.1.4 (p. 114).
  The page of `KPExceptionalResidueStatement` explains why the right-hand side of Theorem II.1.4
  diverges as printed. The expected proof below uses the constant term of `θ` instead.
- The local components are taken with the Hilbert symbol of Kazhdan and Patterson. On both sides
  the cocycles are those of `WeilHilbertSymbol`, and the determinant factor and the defect premise
  `hcoeff` use the same pairing. The isomorphism `e_v` holds for all supplied data. The statement
  assumes `hcoeff` at every place. The adelic cover `D` and its rational lift
  `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, which takes `hcoeff` as an argument, use
  this all-places premise. For the local factor at `v` the defect identity at `v` alone suffices:
  when `ρ_v` sends each torus defect to the inverse of the source symbol at `v`, `σ_v` is the local
  cover of the source (page of `KPFinitePlaceLocalCover`), whatever the kernel homomorphisms at the
  other places.

## The expected proof

1. By `KPExceptionalGlobalKernelStatement`, the constant term of `θ f` along the Borel subgroup is
   `Ĩ_{w₀} f`, the normalized limit at `ω` of the long intertwining integral. The maps `f ↦ θ f` and
   `f ↦ Ĩ_{w₀} f` commute with right translation and have the same kernel on `𝓕₀(ω)`.
2. At the finite place `v`, `𝓕₀(ω)` is spanned by products `f_v ⊗ f^v`. Here `f_v` lies in the
   principal series of `P`, transported along `j_v`, and `f^v` is a section of the other factors.
   This uses the condition on `P` and the independence of the principal series from the choice of
   the maximal abelian subgroup and of the extension (§I.1, p. 58).
3. `Ĩ_{w₀}` factors as a nonzero constant times `I_{w₀,v} ⊗ Ĩ^v` (p. 114). As printed there, the
   factorization lacks the factor `∏_{i<j} ε(χ_{(i,j)})⁻¹`, which is nonzero. So for fixed `f^v`,
   `I f_v ↦ θ(f_v ⊗ f^v)` is well defined on `V₀(ω_v)` by step 1, and `G̃_v`-equivariant. These maps
   span `V_θ`.
4. Some such map is nonzero. `Ĩ_{w₀}` is nonzero, because the local images are nonzero and the
   unramified operators send the spherical vectors to nonzero multiples of spherical vectors.

In the Library this needs, besides `KPExceptionalGlobalKernelStatement`, the identification of
`𝓕₀(ω)` with the restricted tensor product of the local principal series, the factorization of the
global intertwining integral into local ones, and the independence of the principal series from the
inducing datum.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
  page − 33. §II.2, printed p. 118 (PDF p. 85): `V_θ`, `π_θ`, `ω = ⊗_v ω_v` with respect to
  `ℂ[μ_n(k)]`, Theorem II.2.1 with `V₀(ω_v) ≅ Im(I_{w₀} : V(ω'_v) → V(^{w₀}ω'_v))`, and its proof
  from Theorem II.1.4. Printed p. 113 (PDF p. 80): exceptional `ω` and `θ(g, f₀)`. Printed p. 114
  (PDF p. 81): the constant term of `θ` and the factorization of `Ĩ_{w₀}`. §I.1, printed p. 58
  (PDF p. 25): the principal series `V(ω')`, whose class depends only on `ω`. §I.2, printed p. 73
  (PDF p. 40): the remark that the class of `V₀(ω')` depends only on `ω`.
- The local covers at the finite places, with `μ_n(K_v)` identified with `μ_n(K)`, are those of
  `KPFinitePlaceLocalCover` (§0.2, p. 49, of the same source).
