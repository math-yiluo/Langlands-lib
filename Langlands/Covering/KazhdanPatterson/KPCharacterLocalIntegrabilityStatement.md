# Local integrability of characters of the Kazhdan–Patterson covers

The module `Langlands.Covering.KazhdanPatterson.KPCharacterLocalIntegrabilityStatement` states
`KPCharacterLocalIntegrabilityStatement`, Harish-Chandra's local integrability theorem for the
Kazhdan–Patterson covers of `GL_r(F)` over a nonarchimedean local field `F` of characteristic
zero. The form is the one Li proves for finite central covers of the groups of rational points
of connected reductive groups: W.-W. Li, *La formule des traces pour les revêtements de groupes
réductifs connexes. II. Analyse harmonique locale*, Ann. Sci. Éc. Norm. Supér. (4) 45 (2012),
787–859, Théorème 4.3.2 (pp. 820–821) and Corollaire 4.3.3 (p. 821). The distribution character
of an irreducible admissible representation of the cover is given by a locally integrable
function. That function gives the character value at every element over a regular semisimple
element of `GL_r(F)`, and its product with `|D|^{1/2}` is locally bounded. The module does not
prove the statement. Its only declaration is in the namespace `Langlands.KazhdanPatterson`.

## The data

- `F` is a nonarchimedean local field (`IsNonarchimedeanLocalField F`) of characteristic zero
  (`CharZero F`). Li assumes characteristic zero in §§4–5 (p. 790, and the first paragraph of §4,
  p. 812).
- `n` is positive (`NeZero n`), `F` contains a primitive `n`-th root of unity (`hζ`), `n` is
  nonzero in `F` (`hn`), and `hA` records that every element of `μ_n(F)` has order dividing `n`.
- `H` is the Hilbert symbol `KTheory.hilbertNormResiduePairing hζ` or its inverse.
- `r` is positive and `c` is an integer, the twisting parameter.
- `hc` says that the kernel of the projection `typeASteinbergProjection r F` from the Steinberg
  group to `GL_r(F)` is central, and `ψ` is a coefficient map on that kernel taking the value
  `H⁻¹ x y` on every Steinberg defect `typeASteinbergDefect α x y`.
- `G = (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)` is the factor
  set of the Kazhdan–Patterson cover with twist `c`, the same cover as in
  `KPMultisegmentClassificationStatement`. Its
  extension `G.Extension` is the cover `G̃` of `GL_r(F)` by `μ_n(F)`, with projection
  `projection G`.
- `D : LocalSplitData (projection G)` supplies the topology of `G̃`. With it `G̃` is a Hausdorff,
  locally compact, totally disconnected topological group (`D.isTopologicalGroup`, `D.t2Space`,
  `D.locallyCompactSpace`, `D.totallyDisconnectedSpace`); `GL_r(F)` carries the topology of
  `LocalFieldTopology`. The σ-algebra on `G̃` is the Borel σ-algebra. The cover is then an
  `n`-sheeted covering `1 → μ_n(F) → G̃ → GL_r(F) → 1`, the class of covers that Li considers
  (§2.1, p. 790).
- `V` is a complex vector space and `ρ : Representation ℂ G.Extension V` is admissible
  (`hρ : IsAdmissible ρ`, which includes smoothness) and irreducible (`ρ.IsIrreducible`).

## The statement

For these data there is a function `Θ : G.Extension → ℂ` with three properties.

1. **The character is a locally integrable function.** For every Haar measure `μ` on `G̃`, `Θ` is
   locally integrable for `μ` (`LocallyIntegrable Θ μ`), and the distribution character
   `Character.distribution μ ρ hρ`, the trace of `f ↦ ∫ f(g) ρ(g) dμ(g)`, takes the value
   `∫ f(g) Θ(g) dμ(g)` on every Schwartz–Bruhat function `f` on `G̃`.
2. **Values on the regular set.** At every `g ∈ G̃` whose image `projection G g` in `GL_r(F)` is
   regular semisimple (`JacquetLanglands.IsRegularSemisimple`: separable characteristic
   polynomial), the character of `ρ` has the value `Θ g` in the sense of
   `JacquetLanglands.HasCharacterValue`: for every Haar measure `μ`, on some open neighbourhood
   `U` of `g` the character takes the value `Θ g * ∫ f dμ` on every test function `f` supported in
   `U`.
3. **Local boundedness of `|D|^{1/2} Θ`.** Every `g ∈ G̃` has a neighbourhood `U` and a constant `C`
   such that `kpWeylDiscriminantFactor (projection G g') * ‖Θ g'‖ ≤ C` for every `g' ∈ U` over a
   regular semisimple element. Here `kpWeylDiscriminantFactor x = |D(x)|_F^{1/2}` (defined in
   `Langlands.Covering.KazhdanPatterson.KPCharacterLift`), with `D` the adjoint Weyl discriminant
   `BaseChange.weylDiscriminant` and `|·|_F` the normalized absolute value of `F`, as in Li's
   `|D_G|^{1/2}`.

One function `Θ` serves every Haar measure: replacing `μ` by `t μ` multiplies both the character
and the integral `∫ f Θ dμ` by `t`.

## Relation to Li's theorem

Li's Théorème 4.3.2 is local: for an invariant distribution `Θ` on `G̃` that is admissible at a
point `σ̃` over a semisimple `σ ∈ G(F)`, `Θ` is represented near `σ̃` by a locally integrable
function that is locally constant on `G̃_reg`, and `|D_G|^{1/2} Θ` is locally bounded there. The
theorem also gives a local character expansion near `σ̃`, which this statement does not include.
Corollaire 4.3.3 applies the theorem to the character `Θ_π` of every irreducible admissible
representation `π` of `G̃` at every semisimple `σ̃`.

The statement here is the global form, which follows from the local one by standard arguments:

- **From semisimple points to all points.** The set of points near which `Θ_π` is represented by
  a locally integrable function with `|D|^{1/2} Θ_π` bounded is open and invariant under
  conjugation. If `g` lies over `x = su` (Jordan decomposition), `s` lies in the closure of the
  conjugacy class of `x` in `GL_r(F)`. Since the projection is a local homeomorphism with finite
  fibres, some point `σ̃` over `s` lies in the closure of the conjugacy class of `g` in `G̃`. That
  class therefore meets every neighbourhood of `σ̃`, so the open invariant set containing `σ̃`
  also contains `g`.
- **One global function.** The regular set `G̃_reg`, the preimage of the regular semisimple set,
  is open, and its complement, the preimage of the zero set of the discriminant, is a null set
  for Haar measure. The local representatives are locally constant on `G̃_reg`, so they agree
  pointwise on overlaps there. They glue to a function on `G̃_reg`, extended by `0` off it. This
  function is locally integrable and represents `Θ_π`. Near a regular point it is constant on a
  neighbourhood, which gives property 2.
- **Representations that are not genuine.** Li's Théorème 4.3.2 concerns specific (genuine)
  distributions. By Schur's lemma for irreducible admissible representations, `μ_n(F)` acts on
  `ρ` through a character `ω`. Pushing the extension forward along `ω` gives a cover of
  `GL_r(F)` by `ω(μ_n(F))`, on which `ρ` is specific; for trivial `ω` this is the group
  `GL_r(F)` itself, where the statement is Harish-Chandra's theorem. Li makes this reduction in
  the proof of Théorème 3.4.1 (p. 812), and Corollaire 4.3.3 is stated for all irreducible
  admissible `π`. The statement therefore has no genuineness premise.

## Notes on the formulation

- The test functions are `HarmonicAnalysis.SchwartzBruhat G.Extension`, the locally constant
  compactly supported complex functions, Li's `C_c^∞(G̃)`.
- Property 3 bounds `|D|^{1/2} ‖Θ‖` only at points over regular semisimple elements, where Li's
  function `|D_G|^{1/2} Θ` is defined; off the regular set the discriminant vanishes.
- The cover is fixed by `H`, `ψ`, `c` and `D` as in the other local statements of the
  Kazhdan–Patterson modules. Li's results hold for every finite central cover in his class; the
  statement restricts to the Kazhdan–Patterson covers because they are the covers used in the
  comparison with `GL_r(F)`.
