# Rational coefficient systems extending Clozel's coefficient system

Module `Langlands.Shimura.PEL.HarrisTaylorCMClozelRationalCoefficientStatement`, namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`.

## Setting

The variables are those of the Library module
`Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicTransferStatement`. `E` is a totally
real field, `F / E` a CM quadratic extension, and `D : CentralSimpleUnitaryData E F A (r + 1)`
a central simple unitary datum: `A` is a central simple `F`-algebra of dimension `(r + 1)²`
with an involution of the second kind. `L` is an imaginary quadratic field contained in `F`,
`τ₀ : L → ℂ` an embedding, `Φ = harrisCMSection E (algebraMap L F) τ₀` the CM type of `F` that
assigns to a real embedding `τ` of `E` the embedding of `F` above `τ` inducing `τ₀` on `L`, and
`C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ` a family of Harris signature
charts: for each real embedding `τ` an isomorphism `ℝ ⊗_{E,τ} A ≅ M_{r+1}(ℂ)`, complex linear
through `Φ τ`, carrying the involution to a standard one of signature `(r, 1)` at the
distinguished place `C.distinguished` and `(r + 1, 0)` elsewhere.

Through these charts the real points of the similitude group `GG` of `D` (the group of
`g ∈ (ℚ ⊗ A)ˣ` with `g g* = ν(g)` a scalar) are the similitudes of the matrix involution
`σ = harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished` on
`∏_τ M_{r+1}(ℂ)` (`HarrisSignatureCharts.realSimilitudesEquiv`), and its unitary group
`σ.unitary = U(r, 1) × ∏_{τ ≠ d} U(r + 1)` is the matrix model of the real points of the unitary
group `G₀`. For a number field `K` with an embedding `j : K → ℂ` (used as the `K`-algebra
structure of `ℂ`) and an algebraic representation `ρ` of `GG ×_ℚ K`
(`(D.rationalInvolution.baseChange K).AlgebraicRepresentation W`, a family of actions of the
points over every commutative `K`-algebra `S` on `S ⊗_K W`, natural in `S`),
`cmHarrisRealCoefficientRep D C ρ` is the representation of `σ.similitudes` on `ℂ ⊗_{K,j} W`
obtained from the inverse chart, the inclusion `GG(ℝ) → GG(ℂ)` and the action of the complex
points (Library module `Langlands.Shimura.PEL.HarrisTaylorCMBettiCohomology`).

## Statement

`ClozelRationalCoefficientStatement D C` is the following proposition.

For every `wt : EmbeddingIndex F → Fin (r + 1) → ℤ` (a highest weight of `GL_{r+1}` over `F`,
one weight for each complex embedding of `F`, indexed as in
`Langlands.Global.ArchimedeanGL.EmbeddingIndex`) that is strictly decreasing at every index,
there are a number field `K₀` and an embedding `j₀ : K₀ → ℂ` with the following property. For
every number field `K` with an embedding `j : K → ℂ` and every field embedding `ι : K₀ → K` with
`j ∘ ι = j₀`, there are a finite-dimensional `K`-vector space `W` and an algebraic
representation `ρ` of `GG ×_ℚ K` on `W` such that

1. `ρ` is irreducible over an algebraic closure `K̄` of `K`: the representation of `GG(K̄)` on
   `K̄ ⊗_K W` (`ρ.act (AlgebraicClosure K)`) has no invariant subspace other than `0` and the
   whole space (`Representation.IsIrreducible`);
2. `ρ` has regular highest weight (`AlgebraInvolution.IsRegularHighestWeight (r + 1) ρ`, Library
   module `Langlands.Shimura.Coefficients.RegularHighestWeight`);
3. there is an integer `w` such that every real scalar `t ∈ ℝˣ`, as the similitude
   `σ.scalarSimilitude t` of multiplier `t²`, acts on `ℂ ⊗_{K,j} W` through
   `cmHarrisRealCoefficientRep D C ρ` by the scalar `t^w`;
4. there is a morphism of complex Lie algebras `ξ : ∏_τ 𝔤𝔩_{r+1}(ℂ) → End_ℂ(ℂ ⊗_{K,j} W)`
   (`HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ)`) such that the restriction
   `ξK = (cmHarrisRealCoefficientRep D C ρ) ∘ σ.unitaryInclusion` of the representation to the
   unitary group is, with `ξ`, a Clozel coefficient system for `wt`
   (`HarrisSignatureCharts.IsClozelCoefficient`): `ℂ ⊗_{K,j} W` is finite-dimensional, `ξ` is
   irreducible, `ξ` has a highest weight vector of weight `clozelCoefficientWeight Φ wt` for the
   upper triangular Borel subalgebra (the weight at `τ` is
   `(-wt_{Φ τ}(r), …, -wt_{Φ τ}(0))`), and `ξ` is the differential of `ξK` along curves in
   `σ.unitary`.

## Origin

Clozel (*Représentations galoisiennes associées aux représentations automorphes autoduales de
`GL(n)`*, Publ. Math. IHÉS 73 (1991), §5.2) passes from the unitary group to the similitude
group `G`. On printed p. 134, after (5.5), the cohomology condition is stated for an irreducible
rational representation `ξ_ℂ` of `G(ℂ)`, and Clozel chooses a number field `L ⊂ ℂ` over which
both the finite part and `ξ_ℂ` are defined, with `ξ` over `L` and `ξ_ℂ = ξ ⊗_L ℂ`. On p. 135,
(5.7) describes `G(ℂ) ≅ ∏_{i} GL(n, ℂ) × GL(1, ℂ)`, the last factor being the multiplier. On
p. 136, with the exact sequences (5.13)–(5.14), `S` is the maximal split central torus of `G`
(`S ≅ 𝔾_m`, the rational scalars), the multiplier restricted to `S` is the squaring map, and
`S ∩ G₀` is the group `{±1}` of scalars of multiplier `1`. In the coordinates of (5.7) a scalar
`z ∈ S(ℂ)` is `((z · 1)_i, z²)`, so the image of `S` is not the multiplier factor `GL(1, ℂ)`.
On pp. 138–139, before (5.18), the rational representation `ξ₀` of the unitary group `G₀`
attached to the descended representation (Proposition 4.11) is extended to a representation of
`G`. On p. 143, after (5.33) (§5.3, the CM case), Clozel writes `G(ℂ) = S(ℂ) G₀(ℂ)` with
`S(ℂ) ∩ G₀(ℂ) = {±1}`: the extension keeps the action of `G₀(ℂ)` given by `ξ₀`, and
`S(ℂ) ≅ ℂˣ` acts trivially when the integer `P` defined from (5.33) is even and by the character
`z ↦ z⁻¹` when `P` is odd; the central character of `ξ₀` takes the value `(-1)^P` at `-1`, so
the two actions agree on the intersection.

The proposition separates the coefficient system from the finite part: it supplies, over every
number field containing a fixed one, an absolutely irreducible algebraic representation of the
similitude group whose unitary restriction is Clozel's coefficient system for `wt`. It leaves
the integer `w` free; the twist by a power of the multiplier that gives the scalar exponent
required by the central character is a separate step (the Library module
`Langlands.Shimura.Unitary.ClozelCoefficientParity` computes the multiplier exponent
`clozelCoefficientMultiplierExponent`). This is a derived statement.

## Why it holds

Write `n = r + 1` and `I = E →+* ℝ`. Over `ℂ`, `ℂ ⊗_ℚ A ≅ ∏_{φ : F → ℂ} M_n(ℂ)`, and the
involution exchanges the factors of `φ` and of its conjugate `φ̄`. Taking for each `τ ∈ I` the
factor of `Φ τ` gives Clozel's (5.7): `GG_ℂ ≅ ∏_{τ ∈ I} GL_n × 𝔾_m`, `g ↦ ((g_{Φ τ})_τ, ν(g))`.
Since the chart at `τ` is complex linear through `Φ τ`, the composite of the unitary inclusion
`σ.unitary → σ.similitudes`, the map to `GG(ℂ)` and this isomorphism is the inclusion of
`∏_τ U(p_τ, q_τ)` in `∏_τ GL_n(ℂ)`, with multiplier `1`.

For `τ ∈ I` let `κ_τ = clozelCoefficientWeight Φ wt τ`; it is strictly decreasing
(`clozelCoefficientWeight_strictAnti`), in particular dominant. Let `V_τ` be the irreducible
algebraic representation of `GL_n` of highest weight `κ_τ`, and let `ρ_ℂ` be the representation
`⊠_τ V_τ` of `GG_ℂ`, with `𝔾_m` acting trivially. It is irreducible. Its restriction to
`∏_τ U(p_τ, q_τ)` is the restriction of the holomorphic representation `⊠_τ V_τ` of
`∏_τ GL_n(ℂ)`, so its differential along curves in the unitary group is the complex-linear
differential `ξ` of `⊠_τ V_τ` on `∏_τ 𝔤𝔩_n(ℂ)`, an irreducible module of highest weight
`(κ_τ)_τ` for the upper triangular Borel subalgebra: this is clause 4. A real scalar `t` has
image `((t · 1)_τ, t²)`, so it acts by `t^w` with `w = Σ_τ Σ_k κ_τ(k)`: this is clause 3.

The group `GG` is connected reductive over `ℚ`. Choose a number field `K₀ ⊂ ℂ`, finite and
Galois over `ℚ`, that contains `F` and over which `A` splits (`A ⊗_F K₀ ≅ M_n(K₀)`), and let `j₀`
be its inclusion. Every embedding `φ : F → K₀` is `s ∘ incl` for some `s ∈ Gal(K₀ / ℚ)`, so
`A ⊗_{F,φ} K₀ ≅ (A ⊗_F K₀) ⊗_{K₀,s} K₀` is also a matrix algebra and
`K₀ ⊗_ℚ A ≅ ∏_{φ : F → K₀} M_n(K₀)`. The involution exchanges the factors of `φ` and of
`φ ∘ c` (`c` the complex conjugation of `F`), so the multiplier together with one factor from
each pair gives `GG ×_ℚ K₀ ≅ ∏ GL_n × 𝔾_m`, a split group. (Containing the Galois closure of `F`
and splitting `A` is not enough: a conjugate `A ⊗_{F,φ} K₀` may then remain nonsplit.) Choose a
Borel subgroup containing a split maximal torus of `GG ×_ℚ K₀`. The irreducible representations of a split connected reductive group over a
field of characteristic `0` are classified by their dominant highest weights; each of them is
defined over the base field and is absolutely irreducible (Jantzen, *Representations of
Algebraic Groups*, 2nd ed., 2003, Part II, Chapters 2 and 5; Tits, *Représentations linéaires
irréductibles d'un groupe réductif sur un corps quelconque*, J. reine angew. Math. 247 (1971)).
Over `ℂ` the chosen pair is conjugate under `GG(ℂ)` to the pair formed by the diagonal torus
and the upper triangular Borel subgroup in the factors of `Φ τ`. Let `ρ₀` be the irreducible
representation of `GG ×_ℚ K₀` whose highest weight corresponds under this conjugation to the
highest weight `((κ_τ)_τ, 0)` of `ρ_ℂ`, on a finite-dimensional `K₀`-vector space `W₀`. Then
`ℂ ⊗_{K₀,j₀} ρ₀` is irreducible with the same highest weight as `ρ_ℂ`, so
`ρ_ℂ ≅ ℂ ⊗_{K₀,j₀} ρ₀`.

For `K`, `j`, `ι` with `j ∘ ι = j₀`, take `W = K ⊗_{K₀,ι} W₀` and `ρ` the base change of `ρ₀`.
Since `j ∘ ι = j₀`, `ℂ ⊗_{K,j} W ≅ ℂ ⊗_{K₀,j₀} W₀` compatibly with the actions of `GG(ℂ)`, so
`cmHarrisRealCoefficientRep D C ρ` is isomorphic to the representation of `σ.similitudes` given by
`ρ_ℂ`, and clauses 3 and 4 hold for `ρ`. Clause 1 holds because `ρ₀` is absolutely irreducible
and `GG(K̄)` is Zariski dense in `GG_{K̄}`, so a `GG(K̄)`-stable subspace of `K̄ ⊗_K W` is a
subrepresentation. For clause 2 take `K' = ℂ` and the splitting chart
`ℂ ⊗_K (K ⊗_ℚ A) ≅ ∏_{φ : F → ℂ} M_n(ℂ)` (`SplitChart`) with factor set `J = F →+* ℂ` and the
conjugation `φ ↦ φ̄`, which has no fixed point since `F` is totally complex. At the factor `Φ τ`
the chart is the complexification of `C.equiv τ`, and at `\overline{Φ τ}` it is
`x ↦ (f_τ(σ x))^{rt}`, where `f_τ` is the chart at `Φ τ` and `X^{rt}` the transpose of `X` along
the antidiagonal; with this choice the involution is the reversed transpose of the conjugate
factor, as `SplitChart` requires. Take for `x` a highest weight vector of `ρ_ℂ`, `m = 0`, and
`μ_{Φ τ} = κ_τ`, `μ_{\overline{Φ τ}} = 0`. A diagonal point
acts on `x` by `∏_τ ∏_k t_{Φ τ, k}^{κ_τ(k)}`; an upper unitriangular point of multiplier `1`
fixes `x`; and the combined exponents are `κ_τ` at `Φ τ` and `k ↦ -κ_τ(n - 1 - k)` at
`\overline{Φ τ}`, both strictly decreasing.

The module states the proposition and does not prove it.
