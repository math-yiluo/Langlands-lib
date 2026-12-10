# Association of Euler–Poincaré functions of `U(p, q)` and twisted Lefschetz functions of `GL_n(ℂ)`

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincareAssociationStatement`
states, as the proposition `Langlands.RealReductive.UnitaryEulerPoincareAssociationStatement n`,
the association of explicit multiples of an Euler–Poincaré function of `U(p, q)` and of a twisted
Lefschetz function of `GL_n(ℂ)` (Clozel 1991, (3.19) and (4.15)). The functions are only
assumed to have the orbital integrals that `EulerPoincareOrbitalStatement` (for `U(p, q)`) and
`TwistedEulerPoincareFunctionStatement` (for `GL_n(ℂ)`) give them. The scalars are explicit:
`f = (-1)^{pq} binom(n, p)⁻¹ f^EP` and `φ = ε (-1)^{pq} 2^{-n} φ^EP`, where the sign `ε` compares the
twisted character of the coefficient system of `GL_n(ℂ)` with the character of `U(p, q)`. The
section *Derivation of the real-place pairs* below derives
`Langlands.Shimura.ClozelRealPlace.NoncompactPlacePair n` and `CompactPlacePair n` from this
proposition and the other stated items, clause by clause.

The vocabulary is that of `Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs`
(namespace `Langlands.Shimura.ClozelRealPlace`): `MatrixAlgebra n = Unit → M_n(ℂ)`,
`ComplexGroup n = GL_n(ℂ)`, `IsRegular`, `IsElliptic`, `OrbitMeasures`, `UnitaryStableClass`,
`TwistedStableClass`, `IsAssociated` and `HasEllipticTwistedOrbitalIntegrals`. The orbital
integrals are `Langlands.TraceFormula.orbitalIntegral` and `twistedOrbitalIntegral`, Bochner
integrals over the coset spaces of the (twisted) centralizers.

## Statement

Let `p ≤ n`, `q = n - p` and `N = binom(n, p)`. Let `σ` be an involution of `M_n(ℂ)` with
`σ(X) = J X* J`, `J = signatureMatrix n p = diag(1, …, 1, -1, …, -1)` (`p` entries `1`). Then
`U = σ.unitary = U(p, q)`. Put `θ(g) = σ(g)⁻¹` (`σ.inverseUnits`) and `N δ = δ θ(δ)`
(`σ.twistedNorm δ`). Let `κ : Fin n → ℤ`, and let

- `(ξK, ξ)` be a finite-dimensional representation of `U` on `W` with `ξ` irreducible of highest
  weight `κ` (`IsHarrisUnitaryHighestWeight ξ (fun _ => κ)`) and the differential of `ξK`
  (`IsUnitaryDifferential σ ξK ξ`);
- `F` be a finite-dimensional continuous representation of `GL_n(ℂ)` (a `HilbertRepresentation`)
  whose differential `ξF` along complex tangent curves, a representation of
  `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` through `complexification X = (X, X̄)`, is irreducible of highest
  weight `(κ, -w₀κ)` (`fun b => baseChangeWeight κ (!b)`: `κ` on the holomorphic factor);
- `θ_F` be a bounded operator on `F` with `θ_F F(g) = F(θ g) θ_F` and `θ_F² = 1`.

Then there is `ε ∈ {1, -1}` with:

0. **The twisted character.** `tr(F(δ) θ_F) = ε tr ξK(γ)` for all `δ ∈ GL_n(ℂ)` and `γ ∈ U`
   such that `N δ` is conjugate to `γ` in `GL_n(ℂ)`.

Moreover, let `μG`, `μU` be Haar measures on `GL_n(ℂ)` and `U`, and let `φ^EP` on `GL_n(ℂ)`
and `f^EP` on `U` be continuous and compactly supported. Assume:

- (L-ii) `O_{δθ}(φ^EP) = 0` at every `δ` with `N δ` regular and not elliptic, for all orbit
  measures (`OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ) _ (twistedCentralizerLie σ δ) c`);
- (L-iii) `m · O_{δθ}(φ^EP) = tr(F(δ) θ_F)` at every `δ` with `N δ` regular and elliptic, for all
  orbit measures, `m` being the total mass of their centralizer measure;
- (E-ii) `O_γ(f^EP) = 0` at every regular `γ ∈ U` that is not elliptic, for all orbit measures
  (`OrbitMeasures μU (twistedCentralizer (MonoidHom.id U) γ) _ (unitaryCentralizerLie σ γ) c`);
- (E-iii) `m · O_γ(f^EP) = tr ξK(γ)` at every regular elliptic `γ ∈ U`, for all orbit measures
  with centralizer mass `m`.

Put `φ = ε (-1)^{pq} 2^{-n} φ^EP` and `f = (-1)^{pq} N⁻¹ f^EP`. Then:

1. `IsAssociated σ μG μU φ f`;
2. `HasEllipticTwistedOrbitalIntegrals σ μG φ`;
3. at every `δ` with `N δ` regular and elliptic, for every density `c`, every orbit measure `O`
   at `δ` of density `c` and every `M : TwistedStableClass σ μG δ c`,
   `O_{δθ}(φ) = 2^{-n} SO_{δθ}(φ)` (`M.stableOrbitalIntegral φ`).

The hypotheses (L-ii) and (L-iii) are clauses (ii) and (iii) of
`TwistedEulerPoincareFunctionStatement` for `(F, θ_F)`. The hypotheses (E-ii) and (E-iii) are
clauses (ii) and (iii) of `EulerPoincareOrbitalStatement` for `U(p, q)` and the representation
`ξK`, written with the orbit measures of the consumer. For `U = U(n)` (`p = n`), the function
`f^EP = tr ξK / μU(U(n))` satisfies (E-ii) and (E-iii); see the section *Compact case* below.

The design note's clause (a) of S11.7, `tr ρ(f) = ((-1)^{pq}/N) ep(𝔲, K_U; ρ ⊗ ξ_U)`, is not part
of the proposition. It is clause (i) of `EulerPoincareOrbitalStatement` multiplied by the
constant `(-1)^{pq}/N`, and the derivation of `NoncompactPlacePair` takes it from there. Clause (e),
the absolute convergence, is part of `IsAssociated`. Clause (0) is stated only at the `δ` whose
norm is conjugate to a point `γ` of `U`, with `tr ξK(γ)` on the right; it needs no holomorphic
extension of `ξK`. The identity `tr(F(δ) θ_F) = ε tr ξ_κ(N δ)` with the holomorphic extension
`ξ_κ`, valid at every `δ` (derivation of (0) below), is not part of the proposition: for
`p = n = 2` and `δ` with rows `(0, 2)` and `(1, 0)`, `N δ = diag(2, 1/2)` is conjugate to no point
of `U(2)`. The orbital integrals need only the restricted form, since a regular elliptic norm is
conjugate to a point of `U`. The design note records this form of S11.7 in its paragraph
*Lean form*.

The proposition holds for every `κ`. The real-place pairs use it with `κ` strictly decreasing.
For `n = 0`, all groups are trivial and the statement reduces to `m · O = dim W` and
`tr θ_F = ε`.

## Sources

- Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991).
  - §3.4, (3.19), printed p. 118: the definition of association of `φ` on `GL_n(ℂ)` and `f` on a
    unitary group by stable (twisted) orbital integrals. Lemma 3.10 with its proof
    (pp. 118–119) and Corollary 3.11 (p. 118: `tr ρ(f) = ((-1)^{pq}/N) ep(𝔲, K; ρ ⊗ ξ_U)`)
    give Clozel's route, through transfer and Shelstad's theory, which is not used here.
  - Printed pp. 124–125: Lemma 4.5 and its proof. The twisted centralizer `I_v` of a
    `θ`-regular point is canonically isomorphic to the centralizer of its norm (p. 124). At an
    elliptic norm it is the elliptic torus `T_v` (p. 125), and the `θ`-conjugacy classes in the
    stable class are measured by `H¹(F_v, I_v)`, because `H¹(F_v, Res GL(n)) = 1` by Shapiro's
    lemma. By Kottwitz, `H¹(F_v, T_v)` is dual to `π_0` of the fixed points of the dual torus.
    For `T_v ≅ U(1)^n` this group has order `2^n`. Page 125 also has a sentence on elliptic
    orbital integrals: for non-trivial `ξ_v`, the twisted orbital integrals of `φ_v` at `η` of
    regular elliptic norm are, up to sign, the value at `N(η)` of the character of the
    rational representation of `U(F_v)` into which `ξ_v` descends. Here this is the
    combination of clause (0) with the hypothesis (L-iii); clause (0) itself is a
    finite-dimensional trace identity with no regularity condition on `N δ`.
  - (4.15), printed p. 125: (i) is the matching of stable orbital integrals, and (ii) is the
    vanishing of the *stable* twisted orbital integrals of `φ_v` at the points whose norm does
    not come from `U`. Printed p. 126: (ii) holds automatically for twisted Euler–Poincaré
    functions. The proposition proves the stronger *individual* vanishing (the last clause of
    `IsAssociated`) from (L-ii).
- Clozel–Labesse, *Orbital integrals and distributions*, in *On Certain L-Functions*, Clay Math.
  Proc. 13 (2011), §5, printed pp. 113–114: for `F = E ⊗ E` with `g(e₁ ⊗ e₂) = g e₁ ⊗ θ(g) e₂`
  and `θ` acting by the flip, `trace F(δ) = trace E(γ)` with `γ = N g`. This is clause (0)
  for the flip extension (`ε = 1`); the derivation below gives the same identity by the
  tensor computation. Theorem 5.1 there gives the twisted orbital integrals of Lefschetz
  functions with arbitrary coefficients and the count `d(G) = 2^n`.
- Clozel–Labesse, *Changement de base pour les représentations cohomologiques de certains
  groupes unitaires*, Appendice A (1999).
  - Printed p. 120: Euler–Poincaré and Lefschetz functions, and the number
    `d(G(ℝ)) = #ker[H¹(ℝ, T) → H¹(ℝ, G)]` for a maximal torus `T` of `K_∞`.
  - Théorème A.1.1, printed p. 121: twisted orbital integrals of Lefschetz functions.
  - Printed p. 122: the stable sums, indexed by `𝔇(I, G; ℝ)`.
  - Corollaire A.1.2 and the remark after it, printed p. 123: association with trivial
    coefficients up to a positive constant, and `d(I_p(ℝ)) = binom(n, p)` for the unitary
    group of signature `(n - p, p)`.
- Wallach, *Real reductive groups I* (1988), the proof of Lemma 2.3.1 (2), printed
  pp. 56–57: for a semisimple element `X` of the Lie algebra `𝔤`, `𝔤 = 𝔲 ⊕ V` with `𝔲` the
  centralizer of `X` and `V` the real points of the sum of the eigenspaces of `ad X` with
  non-zero eigenvalue, and the map `(y, x) ↦ exp(ad y) x` from `V × 𝔲` to `𝔤` has surjective
  differential at `(0, X)`, so by the inverse function theorem it maps neighbourhoods onto
  open sets. This is the model of the local slice used below, in the group and for the
  twisted action. The closedness of the regular (twisted) orbits is not printed there; it is
  derived below from the slice and the closed set of points with a given characteristic
  polynomial, as in the Library's module `CartanClosedOrbit` for the adjoint action.
- Wallach 1988, 3.4.10 and 3.4.11, printed pp. 85–86: unitary irreducible representations
  are admissible, with irreducible Harish-Chandra modules. These enter only the section
  *Derivation of the real-place pairs*, for the representations `P` of the consumer.

## Derivation

Throughout, `D = U(1)^n ⊂ GL_n(ℂ)` is the diagonal compact torus.

- **(0).** Let `ξ_κ` be the holomorphic representation of `GL_n(ℂ)` with differential `ξ`. It
  exists because `κ` is the highest weight of a finite-dimensional representation of `𝔤𝔩_n(ℂ)`.
  Its restriction to `U` is `ξK`, because `U(p, q)` is connected and both have differential
  `ξ`. As a representation of the real group `GL_n(ℂ)`, `F` is irreducible with highest weight
  `κ` on the holomorphic factor and `-w₀κ` on the antiholomorphic factor. So
  `F(g) ≅ ξ_κ(g) ⊗ ξ_κ^∨(ḡ)`. Moreover `θ(g) = J ḡ^{-T} J`, and `g ↦ ξ_κ(J ḡ^{-T} J)` is
  isomorphic to `g ↦ ξ_κ^∨(ḡ)`. Hence `F ≅ ξ_κ ⊗ (ξ_κ ∘ θ)` on `V ⊗ V`. On this model,
  `T(v ⊗ w) = w ⊗ v` satisfies `T F(g) T⁻¹ = F(θ g)` and `T² = 1`. Then `θ_F T⁻¹` commutes with
  `F`, so it is a scalar by Schur's lemma, and `θ_F² = T² = 1` forces `θ_F = ε T` with `ε = ±1`.
  For operators `X`, `Y` on `V`, `tr((X ⊗ Y) T) = tr(XY)`, so
  `tr(F(δ) θ_F) = ε tr(ξ_κ(δ) ξ_κ(θ δ)) = ε tr ξ_κ(N δ)`. If `N δ` is conjugate to `γ ∈ U`, this is
  `ε tr ξ_κ(γ) = ε tr ξK(γ)`.
- **Elliptic regular points.** A regular semisimple `g` with eigenvalues of modulus `1` is
  conjugate to a point of `D`, and `D ⊂ U(p, q)` because `J` is diagonal. Let `γ ∈ U` be regular
  and elliptic. Eigenvectors for distinct eigenvalues `λ ≠ μ` of modulus `1` are `J`-orthogonal
  (`⟨v, w⟩ = λ μ̄ ⟨v, w⟩`), so they are anisotropic. Hence the centralizer `T_γ` of `γ` in `U` is
  `g D g⁻¹` for the matrix `g` of an eigenbasis normalized by `|⟨v_i, v_i⟩_J| = 1`. Let
  `N δ` be regular and elliptic. The twisted centralizer `I_δ = {x | x⁻¹ δ θ(x) = δ}` commutes
  with `(δ ⋊ θ)² = N δ`: from `x⁻¹ δ θ(x) = δ` one gets `θ(x)⁻¹ θ(δ) x = θ(δ)`, hence
  `x⁻¹ N δ x = N δ`. So `I_δ` lies in `Z(N δ) = g (ℂ^×)^n g⁻¹`. It is compact of dimension `n`
  (Clozel 1991, pp. 124–125: `I_δ ≅ T_{Nδ}`, the elliptic torus), so it is the maximal compact subgroup `g D g⁻¹`.
- **The masses.** Conjugation by `g ∈ GL_n(ℂ)` preserves the trace form `Re tr(XY)` and commutes
  with `exp`. So it carries a Haar measure of trace-form density `c` on `D` to the Haar measure of
  density `c` on `g D g⁻¹` (`HasTraceDensity`; a Haar measure is determined by its density). Hence
  for a fixed `c`, all centralizer measures of `OrbitMeasures` at regular elliptic `γ ∈ U` and at
  `δ` with regular elliptic norm have the same total mass `m(c)`. This mass is positive and
  finite: an `OrbitMeasures` structure of density `c` exists only for `c > 0`, since a Haar
  measure gives the exponential of a box a mass of the order of its volume.
- **The counts.** Let `γ ∈ U` be regular and elliptic, with eigenvalues `λ_1, …, λ_n`. A point
  `γ' ∈ U` conjugate to `γ` in `GL_n(ℂ)` has `J`-orthogonal anisotropic eigenvectors `v_i`. By
  Sylvester's law, the signs `s_i = sign ⟨v_i, v_i⟩_J` contain exactly `p` entries `+1`. Two such
  points are `U`-conjugate if and only if their sign vectors agree: the map `v'_i ↦ v''_i` of
  normalized eigenbases is `J`-unitary. Each sign vector occurs, for a diagonal matrix with
  permuted eigenvalues. So a `UnitaryStableClass` at `γ` has `size = binom(n, p) = N`. This is
  `d(I_p(ℝ)) = binom(n, p)` of Clozel–Labesse 1999, p. 123. Let `N δ` be regular and elliptic.
  The `θ`-classes of the points `δ'` with `N δ'` conjugate to `N δ` are parametrized by
  `H¹(ℝ, I_δ) = H¹(ℝ, U(1)^n)`, of order `2^n` (Clozel 1991, pp. 124–125). So a `TwistedStableClass`
  at `δ` has `size = 2^n`. For the twisted classes, the consumer's stable class (conjugate
  norms) is the stable `θ`-class for `GL_n`.
- **Every regular `γ ∈ U` is a norm.** The eigenvalues of a regular `γ ∈ U` are either of
  modulus `1`, with anisotropic eigenlines, or come in pairs `μ`, `μ̄⁻¹`, `|μ| ≠ 1`, whose isotropic
  eigenlines pair nondegenerately. So the centralizer of `γ` in `U` consists of the matrices
  acting by `t`, `|t| = 1`, on each anisotropic eigenline and by `(a, ā⁻¹)`, `a ∈ ℂ^×`, on each
  pair. It is `U(1)^a × (ℂ^×)^b`, in which every element is a square. Write `γ = δ²` there. For `δ ∈ U`,
  `θ(δ) = σ(δ)⁻¹ = δ`, so `N δ = δ² = γ`.
- **Absolute convergence.** Let `γ ∈ U` be regular. The set `S` of points of `U` with the
  characteristic polynomial of `γ` is closed. The `U`-orbit of `γ` is open in `S`: near a point
  `γ'` of `S`, the elements of `U` are conjugates of points of the centralizer of `γ'` near `γ'`,
  and in that centralizer `γ'` is the only nearby point of `S`, since the eigenvalues of a
  separable polynomial are isolated. Hence every orbit in `S` is open in `S`, and each orbit is
  closed, being the complement in `S` of the union of the others. This is the argument of
  `CartanClosedOrbit` for adjoint orbits; the local slice is that of the proof of Wallach
  1988, Lemma 2.3.1 (2), pp. 56–57. The same argument
  applies to the set `S'` of `δ'` with `N δ'` of the characteristic polynomial of `N δ`. Let `Z` be
  the centralizer of `N δ''` for a point `δ''` of `S'`, and `A = Ad(δ'') ∘ dθ`, so that
  `A² = Ad(N δ'')`. Then `(x, t) ↦ x⁻¹ t δ'' θ(x)` from `GL_n(ℂ) × Z` is a submersion at `(1, 1)`,
  because `1 - A` is invertible on the sum of the eigenspaces of `Ad(N δ'')` with eigenvalue
  `≠ 1`. Moreover `N(t δ'') = t θ_{δ''}(t) N δ''` with `θ_{δ''} = Ad(δ'') ∘ θ` preserving `Z`. So a
  point `t δ''` of `S'` with `t` near `1` has `t θ_{δ''}(t) = 1`, and then `t = s θ_{δ''}(s)⁻¹` for
  some `s` near `1`, so `t δ''` is `θ`-conjugate to `δ''`. Hence the `θ`-class of `δ` with `N δ`
  regular is closed. For classes meeting `U(n)` this is
  also `TwistedOrbitProperStatement`. The orbit map from the coset space of the (twisted)
  centralizer onto a closed orbit is a homeomorphism: it is a continuous bijection, and a
  σ-compact locally compact group acts openly on a locally compact homogeneous space. So
  `x ↦ f(x⁻¹ γ x)` and `x ↦ φ(x⁻¹ δ θ(x))` descend to continuous compactly supported functions on
  the coset spaces. The quotient measure of `OrbitMeasures` is regular (`IsCompatible`), hence
  finite on compact sets, so these functions are integrable. This gives the first two clauses
  of `IsAssociated`.
- **Values.** Let `s = (-1)^{pq}`. With the masses and (0), the hypotheses give, for density `c`:
  - at regular elliptic `γ' ∈ U`, `O_{γ'}(f) = s N⁻¹ m(c)⁻¹ tr ξK(γ')`;
  - at `δ'` with `N δ'` regular, elliptic and conjugate to `γ ∈ U`,
    `O_{δ'θ}(φ) = ε s 2^{-n} m(c)⁻¹ ε tr ξK(γ) = s 2^{-n} m(c)⁻¹ tr ξK(γ)`;
  - at non-elliptic regular points, both vanish ((E-ii), (L-ii)).

  Conjugate points of `U` have the same `tr ξK`, since `tr ξK = tr ξ_κ` on `U`.
- **The matching clause of `IsAssociated`.** Let `γ ∈ U` be regular, `M` a `UnitaryStableClass` and
  `M'` a `TwistedStableClass` at `δ` with `N δ` conjugate to `γ`, both of density `c`. The first
  half (`γ` not a norm) is vacuous. If `γ` is elliptic, every representative of `M` is regular,
  elliptic and conjugate to `γ`, and there are `N` of them. So
  `SO_γ(f) = N · s N⁻¹ m(c)⁻¹ tr ξK(γ) = s m(c)⁻¹ tr ξK(γ)`. Every representative `δ_j` of `M'` has
  norm conjugate to `γ`, and there are `2^n` of them, so
  `SO_{δθ}(φ) = 2^n · s 2^{-n} m(c)⁻¹ tr ξK(γ) = s m(c)⁻¹ tr ξK(γ)`. If `γ` is not elliptic, all
  representatives are regular and not elliptic, and both sums vanish.
- **The last clause of `IsAssociated`.** If `N δ` is regular and conjugate to no point of `U`,
  then it is not elliptic, because elliptic regular points are conjugate to points of `D ⊂ U`.
  So (L-ii) gives `O_{δθ}(φ) = 0`.
- **(2).** The vanishing at non-elliptic norms is (L-ii). If `N δ` is elliptic and `N δ'` is
  conjugate to `N δ`, then both values equal `s 2^{-n} m(c)⁻¹ tr ξK(γ)` for a point `γ ∈ D` conjugate
  to `N δ`.
- **(3).** The `2^n` representatives of `M` all have this value, so
  `O_{δθ}(φ) = 2^{-n} SO_{δθ}(φ)`. The individual value is the stable sum divided by `2^n`, not
  the stable sum. In the check of the design note (`n = 1`, `κ = 0`, `φ = φ^EP / 2`), each of the
  two rays over `e^{2iα}` has orbital integral `1/2`.
- **Normalizations.** The proposition holds for every pair `μG`, `μU` and every common density
  `c`. If `μG` is replaced by `a μG`, then `a⁻¹ φ^EP` satisfies (L-ii) and (L-iii) for the new
  measure: the quotient measure of each orbit is multiplied by `a`. The same holds for `f^EP`.
  No intertwiner is normalized by a transfer. Replacing `θ_F` by `-θ_F` changes the signs of
  `ε` and of the right side of (L-iii). So the set of functions `φ` obtained does not change.
- **Relation to pseudo-coefficients.** The hypotheses (L-ii), (L-iii) concern orbital integrals
  only, and the proposition says nothing about the traces of `φ`. A continuous function with
  these orbital integrals need not be smooth: for `n = p = 1`, `κ = 0`, `θ_F = 1`, with
  `μG = dt dα/2π` and the probability Haar measure on `U(1)`, the function
  `φ^EP(z) = 2 max(1 - |log |z||, 0)` has (L-ii) and (L-iii) (each twisted class is a ray, and
  the profile has integral `2`), and it is not differentiable at `|z| = 1`. Suppose now that
  `κ` is strictly decreasing, as in the real-place pairs below, and that `φ^EP` is a function
  given by `TwistedEulerPoincareFunctionStatement`: smooth, compactly supported, bi-`K`-finite,
  with the Lefschetz identity (i) as well as (ii), (iii). Let `π_κ` be the unitary irreducible
  representation with the infinitesimal character of `baseChangeWeight κ`
  (`ComplexRegularUnitaryStatement`). Choose `I₀` with
  `ep(θ, π_κ ⊗ F; I₀, θ_F) = (ε s 2^{-n})⁻¹` (by `TwistedEulerPoincareValueStatement`, `I₀` is
  one of the two intertwiners of square one). Then `φ` is the trace normalization `φ_{I₀}` of
  `TwistedPseudoCoefficientStatement`, a twisted pseudo-coefficient in Clozel's sense (3.16).
  All three statements cited here assume `κ` strictly decreasing. For other `κ` the
  proposition still gives the orbital conclusions, but the identification is not claimed: for
  `n = p = 2`, `κ = (0, 0)`, `F` trivial and `θ_F = 1`, the hypotheses of the proposition hold
  and Lefschetz functions exist, while `TwistedEulerPoincareValueStatement` and
  `TwistedPseudoCoefficientStatement` do not apply.

## Compact case

For `p = n`, `U = U(n)` is compact, `q = 0`, `N = 1`, `s = 1`. Every regular `γ ∈ U(n)` is
elliptic, so (E-ii) is vacuous. Let `f^EP = tr ξK / μU(U(n))`. It is continuous, because `ξK` is: for `X` in the Lie algebra of `U`,
`IsUnitaryDifferential` and the homomorphism property make `t ↦ ξK(exp tX)` differentiable with
derivative `ξK(exp tX) ξ(X)`, so `ξK(exp X) = exp ξ(X)`. Since `exp` is a local homeomorphism at
`0`, `ξK` is continuous at `1`, hence everywhere. It has
compact support. At a regular `γ` with centralizer `T` and orbit measures of centralizer mass
`m`, the Weil formula (`IsCompatible.integral_formula` for the constant function `1`) gives
`m · μ_quot(T\U(n)) = μU(U(n))`. Hence
`m · O_γ(f^EP) = m · tr ξK(γ) μU(U(n))⁻¹ μ_quot(T\U(n)) = tr ξK(γ)`, which is (E-iii). So the
proposition applies to the prescribed character `f = f^EP`, with `φ = ε 2^{-n} φ^EP`.

## Derivation of the real-place pairs

This section derives `Langlands.Shimura.ClozelRealPlace.NoncompactPlacePair n` and
`CompactPlacePair n` from the stated items, clause by clause. The following inputs are not
propositions of the Library; they are identifications that the bridges prove.

- (B1) A structure `R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)` with
  `toUnits = id` and `dagger = compactInvolution n`. Then `K = U(n)`. A map `dθ` as in
  `TwistedEulerPoincareFunctionStatement`.
- (B2) A coefficient system `(F, ξF, θ_F)` for `κ`, for example
  `F = ξ_κ ⊗ (ξ_κ ∘ θ)` on `W ⊗ W` with an inner product, `θ_F` the flip. This needs the
  holomorphic representation `ξ_κ` of `GL_n(ℂ)` with differential `ξ` and its continuity.
  Also the Harish-Chandra modules `(ρF, dF)` (`HarishChandraModuleExistsStatement`) and the
  restriction `θ_FK`.
- (B3) A `ComplexGroupRepresentation n` gives a `HilbertRepresentation` `V` (same space and
  action, `U = id`). It is admissible (`RealReductiveGroup.isAdmissible_of_isIrreducible_isUnitary`
  gives `Archimedean.IsAdmissible`, from which `IsAdmissibleLC` is to be derived), its
  Harish-Chandra module exists (`HarishChandraModuleExistsStatement`, proved in the module
  `HarishChandraModuleExistsProof`), and it is irreducible
  (Wallach 1988, 3.4.11), hence of finite length. An
  intertwiner `I` of `V` with `V ∘ θ` restricts to the Harish-Chandra space, because
  `θ(U(n)) = U(n)`.
- (B4) For `U(n - 1, 1)` (`unitaryGroup n (n - 1)`, a `RealReductiveGroup` on
  `(noncompactInvolution n).unitary`), the hypotheses of `EulerPoincareOrbitalStatement`
  (`IsConnectedRealPoints`, connectedness, `⁰G = G`). The representation `ξK` as a
  `HilbertRepresentation` (continuity as in the compact case). The translation of its
  orbital measure data and of "elliptic regular" to `OrbitMeasures` and
  `IsRegular ∧ IsElliptic`. Its smooth compactly supported bi-`K`-finite functions as
  `IsTestFunction` and `IsBiFinite (harrisUnitaryK n Unit ())` (extension of a smooth function on
  the closed submanifold `U(n - 1, 1)` to the matrix entries). Its trace and
  `ep(𝔤, K; P ⊗ ξK)` as `HasTrace P.action μU _ 1 _` and `P.eulerPoincare ξK ξ`.
- (B5) `IsHarrisUnitaryDifferential ξK ξ` is `IsUnitaryDifferential (noncompactInvolution n) ξK ξ`
  for `I = Unit`. Also `σ X () = J X* J` with `J = signatureMatrix n (n - 1)` for
  `σ = noncompactInvolution n` and `J = signatureMatrix n n = 1` for `compactInvolution n`
  (`AlgebraInvolution.adjoint_apply`, `signatureUnit⁻¹ = signatureMatrix`).
- (B6) Linearity of `HasTrace` in the function and in the operator: from
  `HasTrace action μ φ B t`, one gets `HasTrace action μ (a φ) (b B) (a b t)`.

**`NoncompactPlacePair n`.** Let `1 ≤ n`, `κ` strictly decreasing, `(W, ξK, ξ)` as in the
consumer, and `μG`, `μU` Haar measures. Take `p = n - 1`, so `q = 1`, `N = n`,
`s = (-1)^{n-1}`, and `σ = noncompactInvolution n`.

1. Choose `(F, ξF, θ_F)` by (B2) and `R`, `dθ` by (B1). This proposition gives `ε`.
2. `TwistedEulerPoincareFunctionStatement n` (with `σ`, `J = signatureMatrix n (n - 1)`, `R`,
   `dθ`, `F`, `θ_F`, `μG`, the neighbourhood `univ`) gives `φ^EP`. It is a bi-`U(n)`-finite test
   function, with the Lefschetz identity (i), (L-ii) and (L-iii).
3. `EulerPoincareOrbitalStatement (unitaryGroup n (n - 1))` (with `ξK` as a representation of
   `U(n - 1, 1)`, `μU`, the neighbourhood `univ`) gives `f^EP`, by (B4). It is a smooth compactly
   supported bi-`K`-finite function with `tr P(f^EP) = ep(𝔤, K; P ⊗ ξK)` for admissible `P` of
   finite length, (E-ii) and (E-iii).
4. Witnesses: `φ = ε s 2^{-n} φ^EP` and `f = s n⁻¹ f^EP`.

Clause by clause:

- *`IsTestFunction φ`, `IsBiFinite (compactInvolution n).unitary φ`*: step 2; both properties are
  preserved under scalar multiples.
- *`IsTestFunction f`, `IsBiFinite (harrisUnitaryK n Unit ()) f`*: step 3 and (B4).
- *`HasTwistedTracesOfWeight σ μG (baseChangeWeight κ) φ`*. Let `P` be a
  `ComplexGroupRepresentation n` and `A ≠ 0` with `A P(g) = P(θ g) A`.
  `TwistedIntertwinerScalarStatement` gives `I` with `I² = 1` and `A = a I`, `a ≠ 0`. By (B3)
  and the Lefschetz identity of step 2, there is `e` with
  `ep(θ, V ⊗ F; I ⊗ θ_F) = e` and `HasTrace P.action μG φ^EP I e`. The consumer's `P` ranges
  over all unitary irreducible representations, tempered or not, and the value of `e` is
  determined in two cases.
  - *`P` without the infinitesimal character of `baseChangeWeight κ`.* The dual of `F` has
    highest weight `(-w₀κ, κ) = baseChangeWeight κ`, so its infinitesimal character is that of
    `baseChangeWeight κ`, and the cohomology of `P ⊗ F` vanishes by Wigner's lemma (design
    note S10.1; Borel–Wallach 2000, I.4.2). Hence `e = 0`. This is the second case of
    `TwistedEulerPoincareValueStatement`, whose hypotheses ask only that `P` be unitary and
    irreducible.
  - *`P` with that infinitesimal character.* `ComplexRegularUnitaryStatement` shows that `P` is
    equivalent to the tempered representation `π_κ` (`κ` is strictly decreasing), and
    `TwistedEulerPoincareValueStatement` gives `e = ±2^n`.

  By (B6), `HasTrace P.action μG φ A (ε s 2^{-n} a e)`. The trace is `0` in the first case and
  `±ε s a ≠ 0` in the second. (`TwistedPseudoCoefficientStatement` is not used.)
- *The trace clause for `f`*, with `c = s / n ≠ 0`: for `P : NoncompactRepresentation n`,
  `P` is admissible with irreducible Harish-Chandra module (as in (B3)). Step 3 and (B4) give
  `HasTrace P.action μU f^EP 1 (P.eulerPoincare ξK ξ)`, and (B6) gives
  `HasTrace P.action μU f 1 (c · P.eulerPoincare ξK ξ)`.
- *`IsAssociated σ μG μU φ f`*: conclusion (1) of this proposition, with hypotheses from steps
  2 and 3. Here `(-1)^{(n-1)(n-(n-1))} = s` and `binom(n, n - 1) = n`.
- *`HasEllipticTwistedOrbitalIntegrals σ μG φ`*: conclusion (2).

**`CompactPlacePair n`.** Let `1 ≤ n`, `κ` strictly decreasing, `(W, ξK, ξ)` with
`IsUnitaryDifferential (compactInvolution n) ξK ξ`, and `μG`, `μU`. Take `p = n`, so `q = 0`,
`N = 1`, `s = 1`, `σ = compactInvolution n`, `J = 1`.

1. `(F, ξF, θ_F)`, `R`, `dθ`, `ε` and `φ^EP` as in steps 1–2 above for `σ = compactInvolution n`.
2. `f^EP = tr ξK / μU(U(n))`, the prescribed function. By the section *Compact case*, it is
   continuous with compact support and has (E-ii) and (E-iii).
3. Witness: `φ = ε 2^{-n} φ^EP`.

Clause by clause: `IsTestFunction φ` and `IsBiFinite φ` as above; `HasTwistedTracesOfWeight` as
above, with `compactInvolution n`, the same two cases for every unitary irreducible `P`
(Wigner's lemma off the infinitesimal character of `baseChangeWeight κ`;
`ComplexRegularUnitaryStatement` and `TwistedEulerPoincareValueStatement` at it); and `IsAssociated (compactInvolution n) μG μU φ (fun u =>
tr ξK(u) / μU(univ))` is conclusion (1). Here `(-1)^{n·0} / binom(n, n) = 1`, so the function `f`
of the proposition is the prescribed character.

No other multiple of `φ^EP` is associated with the prescribed `f`: the matching at an elliptic
regular `γ` fixes the scalar, because `tr ξK` does not vanish identically on the regular
elliptic set.

## Use

The bridges `noncompactPlacePair_of_general` and `compactPlacePair_of_general` of the design
note `notes/representation/real-reductive-groups-design.md` (B12.5, B12.6; §5.5, §5.6) follow the
derivation above.
