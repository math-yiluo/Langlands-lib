# Simple descent of twisted matching for cyclic products

`CycleDescentStatement` states the simple descent of twisted endoscopic matching
from a cyclic product `G^{m+1}` to one factor `G`, after Kaletha–Mínguez–Shin–White,
*Endoscopic classification of representations: inner forms of unitary groups*,
arXiv:1409.3731 (2014), file `chap1param.tex`, subsection "Simple descent for
twisted endoscopy" (label `sec:prelsimp`), equations `eq:prelsimpconj` and
`eq:prelsimptf`. In that file `G` is a quasi-split group over a local field with a
pinned automorphism `θ`. The application in view is the general linear factor of
a Levi subgroup of a classical group: `G = GL_n(E)` with `E = F` or a quadratic
extension of a nonarchimedean field `F` of characteristic zero, and `θ` the
identity, the pinned inverse transpose `Endoscopy.glTwist`, or either one composed
with an inner automorphism. The statement asks only for a group `G` and a group
endomorphism `θ`, continuous in the analytic part, so it covers all these cases.
This is the geometric input to Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, Appendix D.2 (pp. 181–182) and §1.10 (p. 30).

## Definitions

- `cycleShift θ m : (Fin (m + 1) → G) →* (Fin (m + 1) → G)` is
  `(g₀, g₁, …, gₘ) ↦ (g₁, …, gₘ, θ g₀)`, written as
  `g i ↦ if i = Fin.last m then θ (g (finRotate (m + 1) i)) else g (finRotate (m + 1) i)`.
  `cycleShift_castSucc` and `cycleShift_last` give the coordinates
  `cycleShift θ m g i.castSucc = g i.succ` and `cycleShift θ m g (Fin.last m) = θ (g 0)`.
  The ordered product of `g` is `(List.ofFn g).prod = g₀ g₁ ⋯ gₘ`.
- `kmswShift θ m` and `kmswProduct` are the conventions of the source:
  `θ̃(g₁, …, gₙ) = (θ gₙ, g₁, …, g_{n-1})` and `Φ(g₁, …, gₙ) = gₙ ⋯ g₁`, with
  `n = m + 1` and `gₖ` stored at index `k - 1`. The source conjugates by
  `h g θ̃(h)⁻¹`; the Library's `TraceFormula.twistedConj θ x δ` is `x⁻¹ δ θ(x)`.
- `IsClassSystem θ N rep` says that for every `γ` the elements satisfying `N γ` are
  exactly the `θ`-conjugates (under the whole group) of the `rep γ r`, and that
  different `r` give different `θ`-classes.
- `cycleCentralizerEquiv θ m δ` is `BaseChange.cyclicProductCentralizerEquiv` for the
  identity chart. This topological group isomorphism goes from the
  `cycleShift θ m`-centralizer of `δ` to the `θ`-centralizer of its ordered product,
  and it takes the first coordinate.
- `IsCentralizerNormalized θ δ μ μZ ν` says that `μZ` is a right-invariant Haar
  measure on the `θ`-centralizer of `δ` and that `ν` is a quotient measure compatible
  with `μ` and `μZ` (`QuotientIntegration.IsCompatible`: the Weil integration formula
  for continuous compactly supported functions, regularity, right invariance).
- `TwistedTransferDatum G θ I` is the geometric side of a twisted transfer for `(G, θ)`
  over an index type `I`. Each `γ : I` stands for a strongly regular stable class of
  an endoscopic group. The datum gives a finite type `Rep γ` of representatives
  `rep γ r` of the rational `θ`-classes with norm `γ`, a transfer factor
  `factor γ δ`, and for every element `δ` a measure `centralizerMeasure δ` on its
  `θ`-centralizer and a measure `quotientMeasure δ` on the left coset space of that
  centralizer.
- `D.Matches SO f h` holds when, for each `γ`,
  `SO γ h = ∑ r, D.factor γ (D.rep γ r) * twistedOrbitalIntegral θ (D.rep γ r) (D.quotientMeasure (D.rep γ r)) f`.
  Here `SO γ : T →ₗ[ℂ] ℂ` is the stable orbital integral at `γ` on a complex vector
  space `T` of endoscopic test functions, and `twistedOrbitalIntegral` is the
  Library's twisted orbital integral `∫ f (x⁻¹ δ θ x) dν(x)` over the left coset space
  of the `θ`-centralizer.
- `D.IsNormalized μ` asks for `IsCentralizerNormalized` at every representative.

The Library has no construction of Kottwitz–Shelstad transfer factors. Transfer
factors, stable orbital integrals and norms therefore enter as data. The single
factor and the cyclic product share the index type `I`, the space `T` and the
functionals `SO`. In the source the endoscopic datum `𝔢` of `(G, θ)` is built from
the datum `𝔢̃` of the product with the same endoscopic group (`eq:prelsimpiso`), so
the two have the same stable classes and the same stable orbital integrals.

## The statement

`CycleDescentStatement` is a conjunction of an algebraic part and an analytic part.

**Algebraic part.** For every group `G`, endomorphism `θ` and `m : ℕ`:

1. Orientation. Index reversal `x ↦ (i ↦ x (Fin.rev i))` intertwines
   `cycleShift θ m` with `kmswShift θ m`. It carries `kmswProduct` to the ordered
   product: `kmswProduct (x ∘ rev) = (List.ofFn x).prod`. The source's
   `eq:prelsimpconj` holds in its own coordinates:
   `kmswProduct (h * g * kmswShift θ m h⁻¹) = h (Fin.last m) * kmswProduct g * θ (h (Fin.last m))⁻¹`.
2. In the coordinates used here,
   `(List.ofFn (twistedConj (cycleShift θ m) x δ)).prod = twistedConj θ (x 0) (List.ofFn δ).prod`.
3. `(1, …, 1, g)` (that is, `Fin.snoc 1 g`) has ordered product `g`. Every `δ` is
   `cycleShift θ m`-conjugate to `(1, …, 1, (List.ofFn δ).prod)`.
4. Rational classes. `δ` and `δ'` are `cycleShift θ m`-conjugate exactly when their
   ordered products are `θ`-conjugate. With 3, the ordered product is a bijection from
   the twisted classes of `G^{m+1}` onto the `θ`-classes of `G`.
5. Geometric classes. Let `ι : G →* Ḡ` be a homomorphism and `θ̄` an endomorphism of
   `Ḡ` with `θ̄ ∘ ι = ι ∘ θ`. Then `ι ∘ δ` and `ι ∘ δ'` are `cycleShift θ̄ m`-conjugate
   in `Ḡ^{m+1}` exactly when `ι` of their ordered products are `θ̄`-conjugate in `Ḡ`.
   Take `Ḡ` to be the points over an algebraic closure: then this is the source's
   bijection of twisted classes of the algebraic groups, restricted to rational
   elements.
6. Norms. Suppose `rep` is an `IsClassSystem` for a relation `N` on `G`, and the
   ordered products of `rep'` are the `rep` reindexed by bijections `e γ`. Then
   `rep'` is an `IsClassSystem` on `G^{m+1}` for the relation "`N γ` holds at the
   ordered product". The source shows that `γ` is a norm of `δ̃` exactly when it is
   a norm of `Φ(δ̃)`. So representatives of the single-factor classes with norm `γ`
   lift to a complete and irredundant system for the product.

**Analytic part.** Let `G` be a second countable, locally compact Hausdorff
topological group with Borel σ-algebra and a Haar measure `μ`. Let `θ` be continuous
and `m : ℕ`.

7. Centralizer measures. Let `μZ` be a right-invariant Haar measure on the
   `θ`-centralizer of the ordered product of `δ`. Its pushforward
   `μZ.map (cycleCentralizerEquiv θ m δ).symm` is a right-invariant Haar measure on
   the `cycleShift θ m`-centralizer of `δ`, and `cycleCentralizerEquiv θ m δ` carries
   it to `μZ`.
8. Descent of matching. The data are:
   - a datum `D` on `(G, θ)`, normalized against `μ`, with closed `θ`-orbits at its
     representatives (`IsClosedEmbedding (twistedOrbitFunction θ (D.rep γ r) id)`);
   - a datum `D'` on `(G^{m+1}, cycleShift θ m)` over the same `I`, normalized against
     the product Haar measure `Measure.pi fun _ => μ`;
   - bijections `e γ : D'.Rep γ ≃ D.Rep γ` with
     `(List.ofFn (D'.rep γ r)).prod = D.rep γ (e γ r)`;
   - centralizer measures of `D'` carried to those of `D` by `cycleCentralizerEquiv`;
   - a factor `ΔK` in the source's coordinates with
     `D'.factor γ x = ΔK γ (x ∘ rev)` and, at the representatives,
     `ΔK γ g = D.factor γ (kmswProduct g)`. This is `eq:prelsimptf`,
     `Δ[𝔢̃](γ, δ̃) = Δ[𝔢](γ, Φ(δ̃))`, which the source proves for its normalized
     transfer factors (the Whittaker normalization in the quasi-split case). Index
     reversal is an isomorphism of twisted groups that preserves the product pinning,
     and pulling the factor back along it gives the factor in the coordinates used
     here.

   Under these hypotheses three conclusions hold for `ψ : Fin (m + 1) → SchwartzBruhat G`:
   - if `h` matches the ordered convolution `BaseChange.convolutionProduct μ ψ`
     `= ψ₀ * (ψ₁ * (⋯ * ψₘ))` for `D`, then `h` matches the pure tensor
     `SchwartzBruhat.piTensor ψ` for `D'`;
   - fix any linear stable evaluation `S : T →ₗ[ℂ] ℂ`. Suppose `(f, z)` lies in the
     complex span of the pairs `(piTensor ψ, S h)` with `h` matching
     `convolutionProduct μ ψ` for `D`. Then some single `h` matches `f` for `D'` with
     `S h = z`. Equivalently, for the single-factor matching relation
     `fun φ z => ∃ h, D.Matches SO φ h ∧ S h = z`, every linear combination of tensor
     tests with the corresponding combination of matched values is matched on the
     product with the same total value;
   - if every Schwartz–Bruhat function on `G` matches some `h` for `D`, then every
     Schwartz–Bruhat function on `G^{m+1}` matches some `h` for `D'`.

The statement assumes neither the conclusion of 8 nor any transfer or character
identity on the product. The cited inputs from the source are `eq:prelsimptf` at the
representatives and, through the choice of representatives, the description of norms
in 6. The single-factor inputs are explicit: the normalization of `D`, closed orbits,
and, for the last conclusion, matching existence on `G`.
