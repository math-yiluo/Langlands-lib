# Matching cusp forms for cyclic automorphic induction of a supercuspidal representation

The module `Langlands.BaseChange.CyclicInductionSupercuspidalCuspFormMatchingStatement` states,
as the proposition `CyclicInductionSupercuspidalCuspFormMatchingStatement.{u, v, uW}`, that for
a cyclic extension `E/F` of nonarchimedean local fields of characteristic zero, every
irreducible supercuspidal representation `τ` of `H = GL_m(E)` that is isomorphic to none of its
Galois conjugates `τ ∘ σ₀^k`, `0 < k < d`, has a pair of cusp forms `φ` on `G = GL_{md}(F)` and
`f` on `H` with matching `κ`-orbital integrals in the sense of Henniart–Herb, on which `τ` and
all its conjugates have one and the same nonzero trace. The file states the proposition and
does not prove it.

## Notation (Library)

- `IsCyclicAlgebra σ₀ d` (module `Langlands.BaseChange.Norm`): `E/F` is cyclic of degree `d`
  with generator `σ₀`. `LocalClassField.normSubgroup F E` is the norm group `N_{E/F}(E^×)`.
- `restrictionEmbedding b m : H →* G` and the transfer factor `inductionTransferFactor b κ σ₀ e₀`
  (`Δ^H_G` of Henniart–Herb 3.1–3.3), and `AreKappaMatching b κ σ₀ e₀ μG μH φ f` (module
  `Langlands.BaseChange.CyclicInductionTransfer`, Henniart–Herb 3.6): at every `γ ∈ H` whose
  image in `G` is regular semisimple, `Δ^H_G(γ) Λ^G_κ(φ, γ) = Λ^H(f, γ)`, for every right Haar
  measure on the centralizer that is one measure on the common centralizer in `G`, and for all
  quotient measures compatible with `μG` and `μH`. Here
  `Λ^G_κ(φ, γ) = ∫_{G_γ\G} κ(det g) φ(g⁻¹ γ g) dg` and `Λ^H(f, γ) = ∫_{H_γ\H} f(h⁻¹ γ h) dh`.
- `GeneralLinear.IsSupercuspidal τ` (module
  `Langlands.Representation.Classification.Supercuspidal`): admissible (first component `hτ.1`)
  with vanishing Jacquet coinvariants along every proper block parabolic subgroup and its
  conjugates.
- `entrywiseAut σ m` (module `Langlands.BaseChange.Norm`): the automorphism of `GL_m(E)`
  applying `σ` to every entry. `IsSigmaStable σ m τ` (module
  `Langlands.BaseChange.TwistedCharacter`): `τ` is isomorphic to `τ ∘ entrywiseAut σ m`.
- `HasVanishingConstantTerms f` (module `Langlands.BaseChange.CuspForm`): for every proper
  standard block parabolic subgroup with unipotent radical `U`, every Haar measure on `U` and all
  `x, y`, the function `u ↦ f(x u y)` is integrable on `U` with integral `0`.
- `Character.distribution μ ρ hρ f` (module `Langlands.Representation.Character.Basic`): the
  trace of the finite-rank operator `ρ(f) = ∫ f(x) ρ(x) dμ(x)`, integrated over the whole group.

## Statement

`CyclicInductionSupercuspidalCuspFormMatchingStatement.{u, v, uW}` quantifies over a field
`F : Type u` with `[ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
[CharZero F]`; a field `E : Type v` with `[ValuativeRel E] [TopologicalSpace E]
[IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]`;
`σ₀ : E ≃ₐ[F] E` and `d m : ℕ` with `IsCyclicAlgebra σ₀ d` and `0 < m`; a continuous character
`κ : Fˣ →* Circle` with kernel `LocalClassField.normSubgroup F E`; an `F`-basis
`b : Module.Basis (Fin d) F E` and `e₀ ≠ 0` in `E` with `σ₀ e₀ = (−1)^{m(d−1)} e₀` (the data of
the transfer factor, Henniart–Herb 3.2–3.3); and a representation
`τ : Representation ℂ (GeneralLinear m E) W` on a complex vector space `W : Type uW` with
`hτ : GeneralLinear.IsSupercuspidal τ`, `τ.IsIrreducible`, and
`¬ IsSigmaStable (σ₀ ^ k) m τ` for every `0 < k < d`. The topologies of `GL_{md}(F)` and
`GL_m(E)` (`LocalFieldTopology.generalLinear_*`) and their Borel σ-algebras are introduced
inside the statement.

The claim: for all Haar measures `μG` on `GL_{md}(F)` and `μH` on `GL_m(E)` there are
`φ : SchwartzBruhat (GeneralLinear (m * d) F)`, `f : SchwartzBruhat (GeneralLinear m E)` and
`a : ℂ` with

1. `HasVanishingConstantTerms φ` and `HasVanishingConstantTerms f`;
2. `AreKappaMatching b κ σ₀ e₀ μG μH φ f`;
3. `a ≠ 0` and `Character.distribution μH τ hτ.1 f = a`;
4. for every `k < d` and every proof `hk` that `τ ∘ entrywiseAut (σ₀ ^ k) m` is admissible,
   `Character.distribution μH (τ ∘ entrywiseAut (σ₀ ^ k) m) hk f = a`.

Remarks on the formulation.

- The extension `E/F` may be ramified, and `τ` is the given representation: nothing is assumed
  on `τ` beyond supercuspidality and the pairwise non-isomorphy of its conjugates.
- Clause 4 is stated for every admissibility proof, so that no particular proof has to be
  named. The value of the distribution does not depend on the proof. The clause is not vacuous:
  `σ₀^k` is `F`-linear, hence a homeomorphism of `E` for the module topology, so
  `entrywiseAut (σ₀ ^ k) m` is an automorphism of the topological group `GL_m(E)`; it carries
  compact open subgroups onto compact open subgroups, and the vectors of `τ ∘ σ₀^k` fixed by
  `K` are the vectors of `τ` fixed by the image of `K`. So the conjugate is admissible. For
  `k = 0` the clause repeats clause 3.
- The traces are taken over the whole group `GL_m(E)` with `μH`, and the functions are
  compactly supported. The cusp forms of Henniart–Herb are compactly supported modulo the
  common scalar subgroup `Z(F_v) = F_v^×` of both groups and transform under it by the
  prescribed character on each side (7.1–7.3, printed pp. 162–165); on `H` this subgroup can
  be smaller than the centre `E_v^×` (remark on printed p. 163). Here a determinant window
  replaces that condition (see the sketch, steps 2 and 3).
- Nothing is asserted about the trace of `φ` against a `κ`-lift of `τ`. The comparison in which
  the statement is used needs only the traces on the side of `H`.

## Use

In the simple trace formula comparison of Henniart–Herb (Theorem 7.7, printed pp. 167–169), the
local functions at one place `v₁` are the pair of Theorem 7.9 (printed p. 172), constructed in
the Appendix (printed pp. 185–192) at a place inert and unramified in the global extension:
matching functions on the two groups, each a finite linear combination of coefficients of
supercuspidal representations, supported in the elliptic regular set, with orbital integrals
that do not vanish identically. Theorem 7.9 imposes neither a given component nor a
prescribed trace; a common nonzero trace on a given component and its conjugates is the
feature of the present derived statement. To induce a given cuspidal
representation `T` of `GL_m` over the global field `E` (the Library statement
`Langlands.Automorphic.Unramified.RestrictedCyclicRegularInductionStatement`), the comparison is
made with the present pair at a place `v₀` where the conjugates of the component `T_{w₀}` are
pairwise non-isomorphic, and `τ = T_{w₀}`; `v₀` may be ramified in `E`. The Library's simple
trace formulas (`Langlands.TraceFormula.GeneralLinearSimpleTraceFormulaStatement` and
`Langlands.TraceFormula.GeneralLinearSimpleWeightedTraceFormulaStatement`) ask for a cusp form
at one place and for elliptic support at another; the pair supplies the cusp forms. Clauses 3
and 4 give one and the same nonzero local trace at `v₀` on the components of `T` and of all
its conjugates. That the side of `H` of the comparison (Henniart–Herb 7.7, the sum over `τ` of
`tr τ(f)`) does not vanish is a global matter that the statement does not assert: it uses, in
addition, nonzero local traces of the components of `T` at the other places and the isolation
of the Galois orbit of `T` by its Hecke eigenvalues at almost all places, as in R2, step K6, of
the Library note `notes/harris/restricted-cyclic-inputs-route.md`.

## Why it is true (sketch)

**Conventions.** Let `Z = F^×`, embedded as scalar matrices in `G` and, through `F ⊂ E`, in
`H`. It is central in both groups and fixed by `σ₀`, and it lies in the centre `E^×` of `H`
with compact quotient `E^×/Z`. Fix the Haar measure `dz` on `Z` with `vol(O_F^×) = 1` and a
Haar measure `de` on `E^×`. On `Z\G`, `Z\H`, `Z\E^×` and `E^×\H` take the quotient measures
`dg/dz`, `dh/dz`, `de/dz` and `dh/de` defined by `μG`, `μH`, `dz` and `de`, so that
`dh/dz = (dh/de)(de/dz)`. Inner products are linear in the first variable. Let `ρ` be an
irreducible unitary representation whose coefficients are square integrable modulo a central
subgroup `Y`. Its formal degree relative to a measure `dy'` on the quotient by `Y` is the
number `d > 0` with `∫ |⟨ρ(x) v, v'⟩|² dy' = ‖v‖² ‖v'‖² / d` (Renard IV.3.3). If the measure is
multiplied by `λ`, the formal degree is divided by `λ`.

Let `γ ∈ H` have regular semisimple image in `G`. Then the commutative algebra `F[γ]` contains
`E`, so the centralizers of `γ` in `H` and in `G` coincide. Call this common centralizer `T_γ`.
Fix a Haar measure `dt` on `T_γ` and take the quotient measures `dg/dt`, `dh/dt` as in
`AreKappaMatching`. If `γ` is elliptic, `T_γ/Z` is compact, and its volume `vol(T_γ/Z)` is
computed with `dt` and `dz`. An element of `H` that is regular in `G` is elliptic in `H`
exactly when it is elliptic in `G` (Henniart–Herb 3.10, printed p. 144).

**The window.** Let `w` be the determinant window `determinantWindow F (md)` (module
`Langlands.BaseChange.DeterminantWindow`), on `G = GL_{md}(F)` and on `H = GL_m(E)` with
`[E : F] = d`. It is the indicator of `0 ≤ ord_F N_{E/F}(det x) < md`, and has two properties:

- (W1) `w(x)` depends only on `det x`. So `w` is invariant under conjugation and constant on
  every coset `yN` of the unipotent radical `N` of a parabolic subgroup. Since
  `det(restrictionEmbedding b m h) = N_{E/F}(det h)` (`determinant_restrictionEmbedding`), the
  window of `G` restricts to the window of `H`, and the value `w(γ)` is the same on both
  sides.
- (W2) For every `x`, `∫_Z w(zx) dz = vol(O_F^×) = 1`, since exactly one coset `ϖ^j O_F^×` of
  scalars moves `x` into the window (paired page of `DeterminantWindow`). Let `Φ` be a
  function on `G` or `H` with `Φ(zx) = Φ(x)` for `z ∈ Z`, integrable modulo `Z`. Then
  `∫ w Φ dμ = ∫_{Z\·} Φ`.

**Notation of the steps.** `τ_u` is the unitary twist of `τ` (step 0) and `τ_i`, `i < d`, its
conjugates, so that `τ_0 = τ_u`; `π_u` is the `κ`-lift of `τ_u` (step 1); `d_G` is the formal
degree of `π_u` relative to `dg/dz`, `d_{H,i}` that of `τ_i` relative to `dh/dz`, and
`d^E_{H,i}` that of `τ_i` relative to `dh/de`; `φ_u` and `f_i` are the windowed coefficients
of `π_u` and of `τ_i`, and `f_u` is the combination of the `f_i` (step 2); `φ` and `f` are the
final functions (step 7). The steps are as follows.

0. **Unitary normalization.** Choose `s ∈ ℂ` such that `τ_u = τ ⊗ |det|_E^{-s}` has unitary
   central character `ω`. For `i < d` put `τ_i = τ_u ∘ entrywiseAut (σ₀^i) m`; so `τ_0 = τ_u`.
   Since `|det x^σ|_E = |det x|_E`, `τ_i` is the twist by `|det|_E^{-s}` of the conjugate
   `τ ∘ σ₀^i`. The `τ_i`, `i < d`, are pairwise non-isomorphic: an isomorphism `τ_i ≅ τ_k`
   with `i < k` gives `τ ≅ τ ∘ σ₀^{k−i}`. The coefficients of `τ_u` are compactly supported
   modulo the centre (Renard VI.2.1). So `τ_u` is unitary and square integrable modulo `E^×`,
   and also modulo `Z` because `E^×/Z` is compact. The same holds for every `τ_i`, which has
   central character `ω ∘ σ₀^i`. All the `τ_i` have one character on `Z`, since `σ₀` fixes
   `Z`.
1. **The lift.** The Library statement `CyclicInductionDiscreteSeriesLiftStatement`
   (Henniart–Herb, Theorem 8.1 (A)(i), printed p. 173) gives an irreducible unitarizable `π_u`
   on `G` with `IsKappaLift b κ σ₀ e₀ τ_u _ π_u _ A c`. That is, `c ≠ 0`, `A ≠ 0`,
   `π_u(x) A = κ(det x) A π_u(x)`, and `tr(π_u(φ') ∘ A) = c tr τ_u(f')` for matching functions
   `φ'`, `f'` with regular support. The trace identity is that of Henniart–Herb 3.7 (printed
   pp. 141–142). The direction of the intertwining relation is the one of the Library's
   `IsKappaLift` and of Henniart–Lemaire 2006, §4.2 (printed p. 1252), where `A` is an
   isomorphism from `κπ_u` to `π_u`. The relation displayed in Henniart–Herb 3.7 (printed
   p. 141), `A π(g) = κ(g) π(g) A`, is written in the inverse direction; their covariance of the
   twisted character in 3.9 (printed p. 143) and the proof of 3.11 use the direction adopted
   here. `π_u` is supercuspidal because the conjugates of `τ_u` are pairwise non-isomorphic
   (Henniart–Herb, Proposition 5.5, printed pp. 152–153). Fix an invariant inner product.
   `A*A` commutes with `π_u`, so it is a positive scalar, and rescaling `A` makes `A` unitary.
   The rescaling multiplies `c` by the same nonzero factor, and we keep the names `A` and `c`.
   Since `κ ∘ det` is trivial on `Z` (`det z = z^{md}`, and `κ^d = 1` because the norm group
   contains `(F^×)^d`), `π_u(x) A π_u(x)⁻¹ = κ(det x) A` depends only on `x` modulo `Z`.
2. **The functions.** Fix unit vectors `u` for `π_u` and `u_i` for `τ_i`. Put
   `ψ(g) = ⟨π_u(g) A u, u⟩` and `ψ_i(h) = ⟨τ_i(h) u_i, u_i⟩`. Let `d_G` be the formal degree of
   `π_u` relative to `dg/dz`, and `d_{H,i}` that of `τ_i` relative to `dh/dz`. Define

   `φ_u = d_G · w · conj ψ` on `G`, `f_i = d_{H,i} · w · conj ψ_i` on `H` for `i < d`, and
   `f_u = c̄ Σ_{i<d} f_i`.

   By unitarity, `conj ψ(g) = ⟨π_u(g⁻¹) u, A u⟩` and `conj ψ_i(h) = ⟨τ_i(h⁻¹) u_i, u_i⟩`. These
   are inverse coefficients `x ↦ ℓ(ρ(x⁻¹) v)` of supercuspidal representations. The Library
   theorem `supercuspidalWindowCoefficientCuspForm` (statement
   `SupercuspidalWindowCoefficientCuspFormStatement`) shows that these windowed functions are
   Schwartz–Bruhat functions with vanishing constant terms. The locally constant function of
   `det x` in that statement is taken to be the constant `d_G` or `d_{H,i}`, and in step 7 the
   function `d_G |det x|^{-s}` or `d_{H,i} |det x|^{-s}`. Sums of such functions again have
   vanishing constant terms, so `f_u` is one as well.
3. **Traces over the whole group.** Let `i, k < d` and let `v, v'` be vectors of `τ_k`. Then
   `⟨τ_k(f_i) v, v'⟩ = d_{H,i} ∫_H w(h) Φ(h) dμH(h)` with
   `Φ(h) = conj ψ_i(h) ⟨τ_k(h) v, v'⟩`. For `e ∈ E^×`,
   `Φ(eh) = conj(ω(σ₀^i e)) ω(σ₀^k e) Φ(h)`, and this factor is `1` on `Z`. So by (W2)
   `⟨τ_k(f_i) v, v'⟩ = d_{H,i} ∫_{Z\H} Φ dh/dz`. This integral is
   `∫_{E^×\H} (∫_{Z\E^×} conj(ω(σ₀^i e)) ω(σ₀^k e) de/dz) Φ(h) dh/de`, an average over the
   compact group `E^×/Z`.
   - If the full central characters `ω ∘ σ₀^i` and `ω ∘ σ₀^k` differ, the average of their
     ratio vanishes and `τ_k(f_i) = 0`.
   - If they agree, the inner integral is `vol(Z\E^×)`, and Schur orthogonality modulo the
     centre `E^×` (Renard IV.3.3, for two representations with the same central character)
     applies. It gives `∫_{E^×\H} Φ dh/de = 0` when `i ≠ k`, the two representations being
     non-isomorphic. When `i = k` it gives `⟨v, u_i⟩ ⟨u_i, v'⟩ / d^E_{H,i}`. Here
     `d^E_{H,i} = vol(Z\E^×) · d_{H,i}`, by the rule for rescaled measures and
     `dh/dz = (dh/de)(de/dz)`.

   Hence `τ_k(f_i) = 0` for `i ≠ k`, and `τ_i(f_i) = ⟨ · , u_i⟩ u_i` has trace `1`. For
   `i = k` the Library theorem `supercuspidalWindowSchurOrthogonality` gives this rank-one
   form directly, with a nonzero constant, which by the computation above is `1 / d_{H,i}`. So
   `tr τ_k(f_u) = c̄` for every `k < d`.
4. **The weighted elliptic orbital integral of the coefficient.** For `γ ∈ G` regular
   elliptic, put `O^G_κ(Ψ, γ) = ∫_{Z\G} κ(det x) Ψ(x⁻¹ γ x) dx/dz`. Let `Θ^A` be the function
   on the regular set that represents the twisted character `h ↦ tr(π_u(h) ∘ A)`
   (Henniart–Herb 3.9, printed p. 143; Henniart–Lemaire 2006, §4.2, printed p. 1252). Then

   `O^G_κ(d_G · conj ψ, γ) = conj Θ^A(γ)`.

   This is the elliptic coefficient formula of Deligne–Kazhdan–Vignéras (Introduction §g,
   formula (a), printed pp. 36–37; proved by Schur smearing in A.3.d and A.3.e (2), printed
   pp. 52–57) with the weight `κ ∘ det` and the operator `A`. The Library states it
   as `KappaSupercuspidalCoefficientOrbitalStatement` (take `v = u` and `ℓ = ⟨ · , u⟩` there).
   It is proved by their argument, in four steps.

   (a) *Weight.* For a test function `h` on `G` (smooth, compactly supported modulo `Z`,
   transforming under `Z` by the inverse central character), let `π_u(h) = ∫_{Z\G} h(g) π_u(g)
   dg/dz` and `h^x(g) = h(x⁻¹ g x)`. Then `π_u(x) π_u(h) π_u(x)⁻¹ = π_u(h^x)`, and with step 1,
   `π_u(x) π_u(h) A π_u(x)⁻¹ = κ(det x) π_u(h^x) A`.

   (b) *Smearing.* Schur orthogonality for `π_u` modulo `Z` gives
   `tr B = d_G ∫_{Z\G} ⟨π_u(x) B π_u(x)⁻¹ u, u⟩ dx/dz` for every finite-rank operator `B`
   (check it on `B = ⟨ · , v'⟩ v`). Take `B = π_u(h) A`. Then (a) gives
   `tr(π_u(h) A) = d_G ∫_{Z\G} κ(det x) ∫_{Z\G} h(g) ψ(x g x⁻¹) dg/dz dx/dz`.

   (c) *Exchange of the integrations.* Near `γ` there are an open set `U` and a compact set
   `C ⊂ Z\G` such that, for `t ∈ U`, the function `x ↦ ψ(x t x⁻¹)` on `Z\G` is supported in
   `C` and equals the function for `t = γ`. This is the Library theorem
   `exists_open_eq_orbitCoefficient` (module
   `Langlands.JacquetLanglands.EllipticCoefficientLocalSupport`), applied to the inverse
   coefficient `conj ψ(g) = ⟨π_u(g⁻¹) u, A u⟩`, after complex conjugation and `x ↦ x⁻¹` (which
   replaces the compact set given there by its image under `x ↦ x⁻¹`). The weight does not
   depend on `t`. So for `h` supported in `ZU` the double integral converges absolutely, and
   `tr(π_u(h) A) = ∫_{Z\G} h(g) · d_G ∫_{Z\G} κ(det x) ψ(x g x⁻¹) dx/dz dg/dz`.

   (d) *The formula.* On `U` this gives
   `Θ^A(γ) = d_G ∫_{Z\G} κ(det x)⁻¹ ψ(x⁻¹ γ x) dx/dz`. Taking complex conjugates, with `κ`
   unitary, gives the displayed formula.

   With `κ = 1` and `A = 1` the formula is the Library theorem
   `generalLinearSupercuspidalCoefficientOrbital`. On `H` that theorem is stated modulo the
   centre `E^×`, with the character at `γ⁻¹`, which is `conj Θ_{τ_i}(γ)` for unitary `τ_i`.
   Passing from `E^×` to `Z` multiplies the orbital integral by `vol(Z\E^×)` and divides the
   formal degree by the same factor. So
   `O^H(d_{H,i} · conj ψ_i, γ) = ∫_{Z\H} d_{H,i} conj ψ_i(h⁻¹ γ h) dh/dz = conj Θ_{τ_i}(γ)` for `γ ∈ H`
   regular elliptic.
5. **The windowed functions.** Let `γ ∈ H` be elliptic and regular in `G`. Then
   `κ(det t) = 1` for `t ∈ T_γ`, because `det t` is a norm from `E` by
   `determinant_restrictionEmbedding`. So the integrands of step 4 at `γ` are invariant under
   `x ↦ t x` for `t ∈ T_γ`, and `∫_{Z\G} = vol(T_γ/Z) ∫_{T_γ\G}`. The same holds on `H`. By (W1)
   the window contributes the constant factor `w(γ)`. Hence

   `Λ^G_κ(φ_u, γ) = w(γ) · conj Θ^A(γ) / vol(T_γ/Z)` and
   `Λ^H(f_i, γ) = w(γ) · conj Θ_{τ_i}(γ) / vol(T_γ/Z)`,

   with the same window value and the same volume on both sides. For instance, if
   `m = d = 1` and `γ` is a uniformizer, then `w(γ) = 0` and both sides vanish.
6. **Matching.**
   - *Elliptic elements.* Let `γ ∈ H` be elliptic and regular in `G`. Henniart–Herb 3.11,
     Remark 2 (printed p. 145), with Lemma 4.3 (printed pp. 148–149) for the passage from the
     identity of distributions of step 1 to functions on the elliptic set, gives
     `|D_G(γ)|^{1/2} Θ^A(γ) = c Δ²(γ) |D_H(γ)|^{1/2} Σ_{i<d} Θ_{τ_i}(γ)`, where
     `Θ_{τ_i}(γ) = Θ_{τ_u}(σ₀^i γ)`. Take complex conjugates and multiply by
     `w(γ) / vol(T_γ/Z)`. By step 5,
     `|D_G(γ)|^{1/2} Λ^G_κ(φ_u, γ) = c̄ conj(Δ²(γ)) |D_H(γ)|^{1/2} Σ_i Λ^H(f_i, γ)`. Now
     multiply by `Δ²(γ)`, a value of the unitary character `κ`, so that
     `Δ²(γ) conj(Δ²(γ)) = 1`. With `Δ = Δ¹ Δ²` and `Δ¹ = |D_G|^{1/2} |D_H|^{−1/2}` (Henniart–Herb
     3.2–3.3; `inductionTransferFactor`), this gives `Δ(γ) Λ^G_κ(φ_u, γ) = Λ^H(f_u, γ)`.
   - *Other regular elements.* Let `γ ∈ H` be regular in `G` and not elliptic. Then
     `Λ^G_κ(φ_u, γ) = 0` and `Λ^H(f_i, γ) = 0` for every `i`, so both sides of the matching
     relation vanish. On `G` the argument is the following.

     Throughout, `γ` is the given element of `H` and `T_γ` its centralizer in `G`. Since `γ`
     is regular semisimple in `G`, `T_γ` is the unit group of the commutative algebra `F[γ]`;
     this algebra commutes with the scalars `E`, so `T_γ` lies in `H` and is the centralizer of
     `γ` there. By `determinant_restrictionEmbedding` the determinant of an element of `T_γ`
     is a norm from `E`, so `κ(det t) = 1` for `t ∈ T_γ`. For any regular semisimple
     `δ ∈ G` with centralizer `T_δ` and a Haar measure `dt_δ` on it, write
     `Λ^G_κ(φ, δ) = ∫_{T_δ\G} κ(det g) φ(g⁻¹ δ g) dg/dt_δ` whenever `κ ∘ det` is trivial on
     `T_δ`; for `δ = γ` this is the weighted orbital integral of the matching relation.

     (i) *A two-block Levi subgroup.* The characteristic polynomial of `γ` over `F` is
     separable, since `γ` is regular semisimple in `G`, and it is reducible, since `F[γ]` is not
     a field (`γ` is not elliptic). Write it as `P₁ P₂` with `P₁`, `P₂` coprime and nonconstant,
     of degrees `n₁ + n₂ = md`. Then there are `y ∈ G` and a block diagonal matrix
     `γ' = y⁻¹ γ y = diag(γ₁, γ₂)`, `γ_j ∈ GL_{n_j}(F)` with characteristic polynomial `P_j`.
     The matrix `γ'` need not lie in `H` (for `F = Q₃`, `E = F(√3)`, `m = 2`, the basis
     `(1, √3)`, `γ = diag(√3, 2√3)` and `y = diag(1, 2, 1, 1)`, the first block of `γ'` does
     not commute with that of multiplication by `√3`). So the centralizer of `γ'` is the
     transported torus `T_{γ'} = y⁻¹ T_γ y`, with the Haar measure transported from `T_γ` by
     `t ↦ y⁻¹ t y`; it need not lie in `H`. For `t ∈ T_γ`,
     `κ(det(y⁻¹ t y)) = κ(det t) = 1`, because the determinant is invariant under
     conjugation. The substitution `g' = y g` in the defining integral of `Λ^G_κ(φ_u, γ')`,
     which carries `T_{γ'} g` to `T_γ y g`, gives
     `Λ^G_κ(φ_u, γ') = κ(det y)⁻¹ Λ^G_κ(φ_u, γ)` (this is the covariance of Henniart–Herb 3.6,
     Remark 2, printed p. 141). So it suffices to show `Λ^G_κ(φ_u, γ') = 0`. Let `P = MN` be
     the standard parabolic subgroup with Levi subgroup `M = GL_{n₁}(F) × GL_{n₂}(F)` and
     unipotent radical `N`. The centralizer `T_{γ'}` lies in `M`: an element commuting with
     `γ'` preserves the kernels `F^{n₁} × 0` of `P₁(γ')` and `0 × F^{n₂}` of `P₂(γ')`.

     (ii) *Coordinates on `T_{γ'}\G`.* Let `K = GL_{md}(O_F)`, so that `G = PK = MNK`.
     Normalize Haar measures `dm`, `dn`, `dk` on `M`, `N`, `K` so that `dg = dm dn dk` in the
     coordinates `g = mnk`. This holds because `dg = dp dk` for `g = pk` with `dp` a left Haar
     measure on `P`, and `dp = dm dn` in the coordinates `p = mn`: left translation by
     `m₀ ∈ M` changes `m` only, and left translation by `n₀ ∈ N` replaces `n` by
     `(m⁻¹ n₀ m) n`. In these coordinates no modular factor occurs. (In the coordinates
     `g = nmk` the density is `δ_P(m)⁻¹`; the substitution `n' = m⁻¹ n m` cancels it.) Writing
     `dm = dt' · d(m mod T_{γ'})` on `M`, with `dt'` the measure on `T_{γ'}` of (i), one gets,
     for every function `Ψ` on `G` that is left invariant under `T_{γ'}` and integrable on
     `T_{γ'}\G`,

     `∫_{T_{γ'}\G} Ψ dg/dt' = ∫_K ∫_N ∫_{T_{γ'}\M} Ψ(mnk) d(m mod T_{γ'}) dn dk`.

     The integrand on the right is invariant under `m ↦ t'm` for `t' ∈ T_{γ'}`. The identity
     holds for compactly supported `Ψ`, because both sides, applied to
     `Ψ(g) = ∫_{T_{γ'}} Φ(t'g) dt'`, give `∫_G Φ dg`; it extends to integrable `Ψ` by monotone
     convergence and Fubini.

     (iii) *The weighted integrand.* Apply (ii) to `Ψ(g) = κ(det g) φ_u(g⁻¹ γ' g)`. It is left
     invariant under `T_{γ'}`, because `κ ∘ det` is trivial on `T_{γ'}` by (i), and it is
     integrable on `T_{γ'}\G`, because orbital integrals of compactly supported locally
     constant functions at regular semisimple elements converge absolutely. Since `κ ∘ det` is
     trivial on `N` (`det n = 1`), `κ(det(mnk)) = κ(det m) κ(det k)`, and by Fubini

     `Λ^G_κ(φ_u, γ') = ∫_K ∫_{T_{γ'}\M} κ(det m) κ(det k) I(m, k) d(m mod T_{γ'}) dk`, with
     `I(m, k) = ∫_N φ_u(k⁻¹ n⁻¹ γ'_m n k) dn` and `γ'_m = m⁻¹ γ' m`.

     (iv) *The unipotent change of variables.* `N` is abelian: its elements are `n = 1 + X`
     with `X` in the upper right block `M_{n₁ × n₂}(F)`, and `dn` is a Haar measure of this
     vector space. Write `γ'_m = diag(a, b)`, with `a` conjugate to `γ₁` and `b` to `γ₂`. Since
     products of two upper right block matrices vanish,
     `n⁻¹ γ'_m n = γ'_m (1 + L(X))` with `L(X) = X − a⁻¹ X b = a⁻¹ (a X − X b)`. The linear map
     `X ↦ a X − X b` is invertible, since `a` and `b` have no common eigenvalue (their
     characteristic polynomials `P₁`, `P₂` are coprime; this is the regularity of `γ` in `G`).
     So `L` is a linear automorphism of `M_{n₁ × n₂}(F)` and multiplies `dn` by the constant
     `|det L|_F`. Hence `I(m, k) = |det L|_F⁻¹ ∫_N φ_u(k⁻¹ γ'_m n k) dn`, which is `0` because
     `φ_u` has vanishing constant terms (take `x = k⁻¹ γ'_m` and `y = k` in
     `HasVanishingConstantTerms`, for the unipotent radical `N`).

     So `Λ^G_κ(φ_u, γ') = 0`, and hence `Λ^G_κ(φ_u, γ) = 0`.

     (v) *The side of `H`.* Return to the original `γ ∈ H`. The same argument applies to each
     `f_i`, over `E` and with weight `1`. The element `γ` is not elliptic in `H` (Henniart–Herb
     3.10, printed p. 144), and its characteristic polynomial over `E` is separable, because it
     divides the characteristic polynomial over `F` of the image of `γ` in `G` (the product of
     its `σ₀`-conjugates). Factor it over `E` as a product of two coprime nonconstant
     polynomials, choose `y_E ∈ H` with `γ'_E = y_E⁻¹ γ y_E` block diagonal, and transport the
     measure on `T_γ` to the centralizer `y_E⁻¹ T_γ y_E` of `γ'_E` in `H`. The unweighted
     orbital integral of `f_i` at `γ` equals that at `γ'_E`, and (ii)–(iv) apply in `GL_m(E)`,
     with `K = GL_m(O_E)` and the two-block Levi subgroup of the factorization. This is the
     parabolic argument of Deligne–Kazhdan–Vignéras (A.3.e (1), printed p. 54; the vanishing
     is stated in Introduction §g, printed p. 37) for unweighted orbital integrals; on `G` the
     weight `κ ∘ det` is carried along as above, since it is trivial on `N` and on the
     centralizer.
7. **Back to `τ`.** Put `φ = |det|_F^{-s} φ_u` on `G` and `f = |det|_E^{-s} f_u` on `H`, with
   normalized absolute values. These are windowed inverse coefficients times
   `|det x|^{-s}`, so step 2 applies to them. Since
   `|det_G(restrictionEmbedding b m γ)|_F = |N_{E/F}(det γ)|_F = |det γ|_E`, the matching
   relation at `γ` is multiplied on both sides by the same number. Since
   `(τ ∘ σ₀^k)(h) = |det h|_E^{s} τ_k(h)`, we get `(τ ∘ σ₀^k)(f) = τ_k(f_u)`. So
   `tr (τ ∘ σ₀^k)(f) = c̄ =: a ≠ 0` for every `k < d`, and `k = 0` gives clause 3. The
   construction is made for the given Haar measures `μG` and `μH`. The constant `c` does not
   depend on them, and all quotient measures are derived from them.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for `GL(n)` (over local non-archimedean
  fields)*, Duke Math. J. 78 (1995), 131–192, file
  `/home/taskhub/central-library/Henniart-Herb--Automorphic Induction for GL(n) (over Local Nonarchimedean Fields)--1995.pdf`
  (printed page = PDF page + 130). §§3.1–3.6, printed pp. 139–141 (embedding, transfer factor,
  matching); 3.7, printed pp. 141–142 (`κ`-lifts and their trace identity on functions with
  regular support; the intertwining relation displayed on p. 141 is written in the direction
  inverse to the one used here, see step 1); 3.9–3.11, printed pp. 143–146
  (twisted characters, their covariance, ellipticity in `H` and in `G`, the character identity
  on the elliptic set); Lemma 4.3, printed pp. 148–149;
  Proposition 5.5, printed pp. 152–153; 7.1–7.3, printed pp. 162–165 (conditions on the global
  test functions); Theorem 7.7, printed pp. 167–169; Theorem 7.9, printed p. 172, with its
  proof in the Appendix, printed pp. 185–192; Theorem 8.1 (A)(i), printed p. 173.
- P. Deligne, D. Kazhdan and M.-F. Vignéras, *Représentations des algèbres centrales simples
  `p`-adiques*, in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984,
  Introduction §g, printed pp. 36–37 (Schur relations, the elliptic coefficient formula (a) and
  the vanishing off the elliptic set); A.3.d and A.3.e, printed pp. 52–57 (the proofs: the
  parabolic calculation for the vanishing in A.3.e (1), printed p. 54, and the Schur smearing
  for the elliptic formula in A.3.d and A.3.e (2)).
- G. Henniart and B. Lemaire, *Intégrales orbitales tordues sur `GL(n, F)` et corps locaux
  proches : applications*, Canad. J. Math. 58 (2006), 1229–1267, §4.2, printed p. 1252 (the
  intertwiner from `κπ` to `π` and the covariance of the twisted character).
- D. Renard, *Représentations des groupes réductifs p-adiques*, IV.3.3, printed pp. 101–102
  (Schur orthogonality modulo a central subgroup with compact quotient), and VI.2.1, printed
  pp. 137–138 (supercuspidal coefficients are compactly supported modulo the centre).

## Derived content

The statement is formulated for this Library; the sources do not state it. Henniart–Herb use
the pair of Theorem 7.9 at an unramified inert place and choose the supercuspidal
representations themselves. The present statement takes the given supercuspidal `τ`, at a place
that may be ramified. In place of conditions 7.2 (iv) and 7.3 (iv) (finite linear combinations
of matrix coefficients of supercuspidal representations; by 7.1 the local functions are
compactly supported modulo the common scalar subgroup `Z(F_v) = F_v^×` of both groups and
transform under it by the prescribed character on each side) it asks for compactly supported functions with vanishing constant terms, the form
required by the Library's simple trace formulas. The construction of the sketch (windowed
conjugate coefficients of the lift and of the conjugates of `τ`, combined with the constant of
the character identity) follows the cusp-form construction of the Library statement
`TwistedSupercuspidalCuspFormMatchingStatement` for base change, with the weight `κ ∘ det` and
the sum over the conjugates of `τ` that automorphic induction requires. The normalization over
the scalars `F^×` is also part of this derivation: the window and its integral over `F^×`, the
averaging over `E^×/F^×` in the trace computation, and the factors `w(γ)` and `vol(T_γ/Z)` in
the orbital integrals.
