# Cartan section lifting on products with polydiscs

## Statement

`ComplexCartanPolydiscSectionLiftingStatement` concerns the following data:

- finite coordinate types `κ` and `ι` in `Type`, either of which may be empty;
- the complex affine space `complexAffineSpaceOfCoordinates ι`, which is `affineSpaceOver ι complexBasePoint`,
  that is `𝔸^ι` over `Spec ℂ`;
- the relative affine space `P = affineSpaceOver κ (complexAffineSpaceOfCoordinates ι)` with fibre
  coordinates `κ` over `𝔸^ι`, and its projection `π = affineSpaceOverProj κ (complexAffineSpaceOfCoordinates ι)`
  to `𝔸^ι`;
- a complex point `c` of `𝔸^ι` and a real number `r > 0`;
- sheaves of modules `G` and `F` over `complexHolomorphicRings P`, the sheaf of scalar
  holomorphic functions on the complex points `P(ℂ)` with values in rings, and a morphism
  `p : G ⟶ F`.

Assume that `G` and `F` are coherent in the sense of `SheafOfModules.IsCoherent` (Stacks
Project, Tag 01BV: of finite type, and over every open the kernel of every map to the module from
a finite free module is of finite type) and that `p` is an epimorphism of sheaves of modules. Let
`Δ = complexAffinePolydisc ι c r`. The statement asserts that the map on sections

`G((πᵃⁿ)⁻¹(Δ)) ⟶ F((πᵃⁿ)⁻¹(Δ))`

induced by `p` is surjective. Here `πᵃⁿ = complexPointMap π` is the continuous map of complex
points, and the open is `(Opens.map (complexPointMap π)).obj Δ`. In coordinates this open is
`ℂ^κ × Δ`, so every section of `F` over `ℂ^κ × Δ` lifts to a section of `G`.

This file states the assertion and does not prove it.

## Coordinates and the polydisc

The complex points of a scheme over `ℂ` carry the Library's point topology. On an affine scheme
this is the topology induced by evaluating global functions (`schemePointTopology_eq_affine`).
The definition `complexAffineCoordinateHomeomorph ι` is a homeomorphism from the complex points
of `𝔸^ι` to the coordinate product `ι → ℂ` with its product topology. It is the composite of
four homeomorphisms:

1. the point-space homeomorphism of the isomorphism of `𝔸^ι` with `Spec ℂ[X_i : i ∈ ι]`
   (`AffineSpace.SpecIso`);
2. `affineSchemePointHomeomorph`, which sends a point of this spectrum to a `ℂ`-algebra map
   from its global sections to `ℂ`;
3. the identification of these global sections with the polynomial ring
   (`spectrumCoordinateAlgEquiv`);
4. `AlgPoint.polynomialPointHomeomorph`, which sends a `ℂ`-algebra map `ℂ[X_i] → ℂ` to the
   family of its values on the variables `X_i`.

So a point goes to its family of coordinates, and the coordinate topology on `ℂ^ι` is the
topology of the complex points.

The definition `complexAffinePolydisc ι c r` is the inverse image under this homeomorphism of
`Metric.ball` of radius `r` about the coordinates of `c`. The metric on the finite product
`ι → ℂ` is the supremum of the coordinate distances, so for `r > 0` this ball is the product of
the open discs of radius `r` about the coordinates of `c` (Mathlib's `ball_pi`). Thus `Δ` is the
open polydisc `{z | |z_i − c_i| < r for every i ∈ ι}`, and it is open in the complex points of
`𝔸^ι`. When `ι` is empty, `𝔸^ι` is the point `Spec ℂ` and `Δ` is all of it; the open
`(πᵃⁿ)⁻¹(Δ)` is then the whole space `ℂ^κ`. When `κ` is empty, `π` is an isomorphism and
`(πᵃⁿ)⁻¹(Δ)` corresponds to `Δ`. The supremum metric is Mathlib's metric on finite products,
and its balls are polydiscs, which are products of discs and Stein.

## Mathematical origin

The statement is Cartan's Theorem B, in its section-lifting form, on the Stein manifold
`X = ℂ^κ × Δ`. Source: H. Cartan, *Faisceaux analytiques sur les variétés de Stein*, Séminaire
Henri Cartan 1951–52, exposé 18 (source `cartan-1951-52-seminaire-expose-18-stein`; the
retained Numdam PDF has SHA-256
`750b33ff7f82bc35358693a73793a92ceb7159fddd72a615b8cffc731f7958d1`, and PDF page = printed
page `18-n` + 1):

- §1, Définition 1 (printed p. 18-2, PDF p. 3): a coherent analytic sheaf is locally a quotient
  `𝒪^p/ℛ` by a coherent subsheaf;
- §4 (printed p. 18-6, PDF p. 7): the H-hull of a compact set `K` is the closed set of points
  `x` with `|f(x)| ≤ sup_K |f|` for all holomorphic `f`, and condition (α) says that the hull of
  every compact set is compact;
- §4, Théorème B (printed p. 18-7, PDF p. 8): on a Stein manifold, `H^q(X, 𝓕) = 0` for
  `q ≥ 1` and every coherent analytic sheaf `𝓕`;
- §5, Corollaire 2 (printed p. 18-8, PDF p. 9): where Theorem B holds, if a subsheaf `𝓙` of a
  sheaf `𝓖` is a coherent analytic sheaf, then every section of `𝓖/𝓙` over `X` lifts to a
  section of `𝓖`. This follows from the cohomology sequence and `H^1(X, 𝓙) = 0`.

The facts on coherent modules over a ringed space are from the Stacks Project, chapter "Sheaves
of Modules", file `modules.tex` at commit `a04446e5` (source
`stacks-closed-immersion-exactness-a04446e5`, folder SHA-256
`a35bfda718ee774de875160239072d121d9d0acd5c43fbc792f2b03a77f64691`; `modules.tex` has SHA-256
`7bd3e9e096717ef6fd458492d8ad91fc9ffe428cfd7dd80e386fae377bb7cb0d`):

- Definition `definition-coherent` (Tag 01BV, source line 1578): coherence, the notion of
  `SheafOfModules.IsCoherent`;
- Lemma `lemma-coherent-abelian` (Tag 01BY, source line 1641), part (3): the kernel of a morphism
  of coherent modules is coherent;
- Lemma `lemma-coherent-structure-sheaf` (Tag 01BZ, source line 1768): if the structure sheaf is
  coherent, a module is coherent if and only if it is of finite presentation.

The specialization runs as follows.

1. `X = ℂ^κ × Δ` is an open subset of `ℂ^(κ ⊔ ι)`, so it is σ-compact. The coordinate functions
   are holomorphic on `X`, separate its points and give local coordinates at every point. Let
   `K ⊆ X` be a nonempty compact set (the hull of the empty set is empty), and write
   `w_i = z_i − c_i` for the base coordinates. The hull of `K` is closed and lies in the set where
   `|z_k| ≤ max_K |z_k|` for each fibre coordinate and `|w_i| ≤ max_K |w_i|` for each base
   coordinate. The projection of `K` to `Δ` is compact, so each `max_K |w_i|` is strictly less
   than `r`. Hence this closed coordinate product is compact and contained in `X`, the hull is
   compact, condition (α) holds, and `X` is Stein.
2. The sections of `complexHolomorphicRings P` over an open are the functions that are, near
   each point, analytic functions of finitely many regular functions (`complexHolomorphicSections`).
   The coordinates of `P` are regular functions, so on `P(ℂ) = ℂ^(κ ⊔ ι)` this is the sheaf of
   holomorphic functions. It is coherent by Oka's theorem (recalled in exposé 18, §1, proof
   of Proposition 1, printed p. 18-2). Over a coherent sheaf of rings, coherence in the sense of
   Tag 01BV agrees with Cartan's Définition 1, since both amount to local finite presentation
   (Tag 01BZ). So the restrictions of `G` and `F` to `X` are coherent analytic sheaves.
3. The kernel `𝓙` of `p` is coherent (Tag 01BY). Since `p` is an epimorphism of sheaves, `F` is
   the quotient `G/𝓙`.
4. By Theorem B, `H^1(X, 𝓙) = 0`. By Corollaire 2 with `𝓖 = G`, every section of `F` over `X`
   lifts to a section of `G`.

The Markdown of `ComplexAffineSectionLiftingStatement` derives that statement from Theorem B on
a product `ℂᴹ × Δ` of an affine space with a small ball. There the base `Yᵃⁿ` is a closed analytic subset of some
`ℂᴺ` and `Δ` is a small open ball in `ℂᴺ` around a point of `Yᵃⁿ`, with trace `V'` on `Yᵃⁿ`.
Through the graph of `fᵃⁿ`, that argument realizes the part `U(ℂ) ∩ (fᵃⁿ)⁻¹(V')` of the affine
open `U(ℂ)` lying over `V'` as a closed analytic subset of `ℂᴹ × Δ` (steps 1 and 2 of its
argument).
