# Kazhdan's density theorem for the Kazhdan–Patterson covers

The module `Langlands.Covering.KazhdanPatterson.KPKazhdanDensityStatement` defines good elements
of a central extension, `IsGoodCoverElement`, and states `KPKazhdanDensityStatement`, the
theorem of W.-W. Li, *La formule des traces pour les revêtements de groupes réductifs connexes.
II. Analyse harmonique locale*, Ann. Sci. Éc. Norm. Supér. (4) 45 (2012), 787–859, Théorème
5.8.10 (p. 855), for the Kazhdan–Patterson covers of `GL_r(F)`. Li presents the theorem as the
analogue for covers of Theorem 0 of Kazhdan, *Cuspidal geometry of p-adic groups*, J. Analyse
Math. 47 (1986). For an anti-genuine Schwartz–Bruhat function `f` on the cover, four conditions
are equivalent: `f` is a combination of differences of functions and their conjugates; the
orbital integrals of `f` at good regular semisimple elements vanish; the characters of the
irreducible genuine representations vanish at `f`; the characters of the irreducible genuine
tempered representations vanish at `f`. The module does not prove the statement. Its
declarations are in the namespace `Langlands.KazhdanPatterson`.

## Good elements

`IsGoodCoverElement p γ`, for a group homomorphism `p : E →* G` and `γ ∈ E`, says that every
`x ∈ E` such that `p x` commutes with `p γ` commutes with `γ`. For a central extension `p` this
says that the centralizer of `γ` in `E` is the full preimage of the centralizer of `p γ` in `G`
(the inclusion of the first in the second always holds). This is Li's definition of a good
element ("bon", §5.5, p. 835): "un élément `γ̃ ∈ M̃` est dit bon si son commutant est l'image
réciproque du commutant de `γ := p(γ̃)`". Li observes there that the orbital integrals of
anti-genuine functions vanish at elements that are not good, which is why condition 2 below
involves only good elements.

## The data

- `F` is a nonarchimedean local field (`IsNonarchimedeanLocalField F`) of characteristic zero
  (`CharZero F`), as Li assumes in §§4–5 (p. 790).
- `n` is positive (`NeZero n`), `F` contains a primitive `n`-th root of unity (`hζ`), `n` is
  nonzero in `F` (`hn`), and `hA` records that every element of `μ_n(F)` has order dividing `n`.
- `H` is the Hilbert symbol `KTheory.hilbertNormResiduePairing hζ` or its inverse; `r` is
  positive and `c` is an integer, the twisting parameter.
- `hc` says that the kernel of the projection `typeASteinbergProjection r F` from the Steinberg
  group to `GL_r(F)` is central, and `ψ` is a coefficient map on that kernel taking the value
  `H⁻¹ x y` on every Steinberg defect `typeASteinbergDefect α x y`.
- `G = (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)` is the factor
  set of the Kazhdan–Patterson cover with twist `c`, the same cover as in
  `KPMultisegmentClassificationStatement`. Its extension `G.Extension` is the cover `G̃` of
  `GL_r(F)` by `μ_n(F)`, with projection `projection G` and inclusion `inl G` of `μ_n(F)`.
- `D : LocalSplitData (projection G)` supplies the topology of `G̃`, making it a Hausdorff,
  locally compact, totally disconnected topological group. `G̃` and the quotient
  `Q = G̃ ⧸ Subgroup.center G̃` carry their Borel σ-algebras.
- `ε : FaithfulCoefficientCharacter (rootsOfUnity n F)` is an injective character of `μ_n(F)`,
  Li's fixed embedding of `μ_m` into `ℂ^×` that defines specific (genuine) representations and
  anti-specific (anti-genuine) functions.
- `μ` is a Haar measure on `G̃`, and `f : SchwartzBruhat G̃` (a locally constant compactly
  supported function) is anti-genuine: `f (inl G a * g) = ε(a)⁻¹ f(g)` for all `a ∈ μ_n(F)` and
  `g ∈ G̃`. These are the functions of Li's `C^∞_{c,−}(G̃)`. On a genuine representation `π`
  (`π(inl G a) = ε(a)`), the operator `π(f) = ∫ f(g) π(g) dμ(g)` depends only on the anti-genuine
  component of `f`.

## The statement

Under these hypotheses `KPKazhdanDensityStatement` asserts `List.TFAE` of the following four
conditions.

1. **Span of differences.** `f`, as a function `G̃ → ℂ`, lies in the complex span of the
   functions `x ↦ h(x) - h(y⁻¹ x y)` with `h` an anti-genuine Schwartz–Bruhat function and
   `y ∈ G̃`. This is Li's condition (a). Li takes `y ∈ G(F)`; conjugation by an element of `G̃`
   depends only on its image in `GL_r(F)` because the extension is central, so the two spans
   agree.
2. **Orbital integrals.** For every `γ ∈ G̃` such that `projection G γ` is regular semisimple
   (`JacquetLanglands.IsRegularSemisimple`: separable characteristic polynomial) and `γ` is good
   (`IsGoodCoverElement (projection G) γ`), for every Haar measure `μγ` on the centralizer
   `Z = twistedCentralizer (MonoidHom.id G̃) γ` of `γ` that is also right invariant, and every
   measure `νγ` on the coset space `LeftQuotient Z = Z \ G̃` (Borel σ-algebra) compatible with
   `μ` and `μγ` (`QuotientIntegration.IsCompatible`: nonzero, regular, right invariant, and
   satisfying the Weil integration formula), the orbital integral
   `orbitalIntegral γ νγ f = ∫ f(x⁻¹ γ x) dνγ(x)` vanishes. This is Li's condition (b). Li's
   orbital integral `I_G̃(γ̃, f)` carries the factor `|D(γ)|^{1/2}` and a normalization of the
   measures, neither of which affects its vanishing.
3. **Characters of genuine representations.** For every complex vector space `W` in `Type` and
   every irreducible admissible representation `π` of `G̃` on `W` that is genuine for `ε`
   (`π (inl G a) w = ε(a) • w`), the distribution character `Character.distribution μ π hπ`
   vanishes at `f`. This is Li's condition (c), for the set `Π_−(G̃)` of irreducible specific
   representations (§3, p. 803).
4. **Characters of genuine tempered representations.** The same for those `π` that are also
   tempered: `IsTemperedModCenter π μZ` for every Haar measure `μZ` on `Q`. This is Li's
   condition (d), for `Π_{temp,−}(G̃)`.

## Li's proof

Li's proof (p. 856) is short given the rest of the paper. Condition (a) implies (b), (c) and (d)
because orbital integrals and characters are invariant distributions, and (c) implies (d)
trivially. Proposition 4.2.6 (p. 820), which rests on the semisimple descent of §4.2 and the
density result on the Lie algebra, Proposition 4.1.5, gives (b) ⇒ (a): an anti-genuine function
all of whose strongly regular orbital integrals vanish lies in the span of the differences
`f^y - f`. Corollary 5.8.9 (p. 855), proved on the way to the invariant local trace formula for
the cover, gives (d) ⇒ (b).

## Notes on the formulation

- **Temperedness.** Li calls an admissible representation tempered when its coefficients lie in
  the weak Harish-Chandra Schwartz space (§2.3, p. 796), and characterizes temperedness by
  Casselman's criterion (Proposition 2.3.2, p. 796). The statement uses the Library's
  `IsTemperedModCenter` (`Langlands.Representation.Classification.Tempered`): admissible, with a
  unitary central character on the centre of `G̃`, and with coefficients in `L^{2+δ}(G̃/Z(G̃))`
  for every `δ > 0`. For irreducible representations this is the usual characterization of
  temperedness; the statement takes it as the meaning of "tempered" in condition 4.
- **Universe of the representation spaces.** Conditions 3 and 4 quantify over representations
  on spaces in `Type`.
- **Measures.** The centralizer of a good regular semisimple `γ` is the preimage of a maximal
  torus of `GL_r(F)`; it is unimodular, so its Haar measures are right invariant, and compatible
  quotient measures exist. Condition 2 quantifies over all of them; the orbital integrals for two
  choices differ by a positive factor.
- **The cover.** The cover is fixed by `H`, `ψ`, `c` and `D` as in the other local statements of
  the Kazhdan–Patterson modules. Li's theorem holds for every finite central cover in his class.
