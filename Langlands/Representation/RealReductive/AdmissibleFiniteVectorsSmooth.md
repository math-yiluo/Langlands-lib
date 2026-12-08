# `K`-finite vectors of admissible Fréchet representations

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group, `K = R.maximalCompact`,
`𝔤 = R.lieAlgebra` and `𝔤_ℂ = R.complexLieAlgebra = ℂ ⊗_ℝ 𝔤`. Let
`π : FrechetRepresentation G` act on `V = π.Space`, and write `V_K` for the `K`-finite
vectors `Langlands.Archimedean.kFiniteVectors π.linearRepresentation K` (the vectors whose
`K`-orbit spans a finite-dimensional subspace) and `V^∞` for `smoothVectorsFrechet R π`.
The Harish-Chandra space `harishChandraSpace R π` is `V_K ∩ V^∞`. See
[HarishChandraModule](HarishChandraModule.md), [Representation](Representation.md),
[SmoothVectors](SmoothVectors.md), [StandardModule](../Archimedean/StandardModule.md) and
[GKModule](../Archimedean/GKModule.md).

The module states `Langlands.RealReductive.AdmissibleFiniteVectorsSmoothStatement` and
does not prove it.

## The statement

`AdmissibleFiniteVectorsSmoothStatement` quantifies over every `𝔸`, `G` and
`R : RealReductiveGroup 𝔸 G`, with the binders and universes `u`, `v`, `w` of
`HarishChandraModule`, and over every `π : FrechetRepresentation G` with
`IsAdmissibleLC π.action K`: every continuous finite-dimensional matrix representation of
`K` has a finite-dimensional space of `K`-intertwiners into `V`. There is no
connectedness, inner-type, unitarity or `Z(𝔤_ℂ)`-finiteness hypothesis. For such `π` it
asserts the following.

- **(i) `K`-finite vectors are smooth.** `V_K ≤ V^∞`, and
  `harishChandraSpace R π = V_K`. The second assertion follows from the first, since the
  Harish-Chandra space is the infimum `V_K ⊓ V^∞`; both are stated so that later
  statements can use either. Consequently every `K`-finite vector has all the iterated
  derivatives `dπ(X₁ ⋯ X_k) v` of `smoothVectorsFrechet` (`X_i ∈ 𝔤`).

The other two clauses are stated for every `ρ : Representation ℂ K (harishChandraSpace R π)`
and every Lie algebra homomorphism `dπ : 𝔤_ℂ → End(harishChandraSpace R π)` with
`IsHarishChandraModuleOf R π ρ dπ`, that is, `ρ(k)` is `π(k)` and `dπ(1 ⊗ X)` is
`lieDerivativeFrechet R π X` on the Harish-Chandra space, and `(ρ, dπ)` satisfies
`R.IsGKModule`. They hold for every such pair and do not assert that one exists. Write
`ι` for the inclusion `(harishChandraSpace R π).subtype` into `V`, and call a subspace
`U` of the Harish-Chandra space a `(𝔤_ℂ, K)`-submodule when `ρ k x ∈ U` and `dπ X x ∈ U`
for all `k : K`, `X : 𝔤_ℂ` and `x ∈ U`. These are the subspaces that
`Langlands.Archimedean.IsIrreducibleGKModule` quantifies over; the Library's
`Langlands.Archimedean.IsGKSubmodule` (module
`Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction`) names the same
two conditions. The statement writes them out and introduces no new predicate.

- **(ii) Irreducibility.** `IsTopologicallyIrreducibleLC π.action` holds if and only if
  `Langlands.Archimedean.IsIrreducibleGKModule ρ dπ` holds. The left side says that `V` is
  nonzero and its only closed `G`-invariant subspaces are `0` and `V`; the right side says
  that the Harish-Chandra space is nonzero and its only `(𝔤_ℂ, K)`-submodules are `0` and
  the whole space.
- **(iii) Closed invariant subspaces and submodules.** For every closed `G`-invariant
  subspace `W` of `V`, the preimage `ι⁻¹ W` (`W.comap ι`) is a `(𝔤_ℂ, K)`-submodule, and the
  closure (`Submodule.topologicalClosure`) of its image `ι(ι⁻¹ W)`, the subspace
  `W ∩ harishChandraSpace R π` (`Submodule.map_comap_subtype`), is `W`. For
  every `(𝔤_ℂ, K)`-submodule `U`, the closure of `ι U` in `V` is `G`-invariant and its
  preimage under `ι` is `U`. Together, `W ↦ ι⁻¹ W` and `U ↦ closure(ι U)` are mutually
  inverse bijections between the closed `G`-invariant subspaces of `V` and the
  `(𝔤_ℂ, K)`-submodules of the Harish-Chandra module, which by (i) lives on `V_K`. This is
  Knapp's Corollary 8.10 without connectedness, unitarity or a Hilbert space, and with
  `(𝔤_ℂ, K)`-submodules in place of Knapp's `𝔤`-invariant subspaces of `V_K`. Taking
  `W = V` and using (i) shows that `V_K` is dense in `V`.

## Why it holds

The argument follows Borel–Wallach 0.2.4 and Knapp, §VIII.2–§VIII.3. Knapp works with a
Hilbert space and needs `K` to act unitarily. Here the orthogonal projections and
orthogonal complements are replaced by integrals over `K` and by the Hahn–Banach theorem,
which `FrechetRepresentation` permits: its carrier is Hausdorff, complete and locally
convex, so continuous functions from a compact space into `V` can be integrated against
finite measures.

*Projections onto `K`-types.* `K` is compact
(`Langlands.RealReductive.RealReductiveGroup.isCompact_maximalCompact`). For an irreducible
continuous representation `γ` of `K` with character `χ_γ` and dimension `d_γ`, the operator
`E_γ v = d_γ ∫_K conj χ_γ(k) π(k) v dk` (normalized Haar measure) is a continuous projection
of `V` onto the isotypic subspace `V(γ)`. Its values are `K`-finite, since the translates of
`χ_γ` span a finite-dimensional space. Admissibility makes `V(γ)` finite-dimensional: it is
the image of `Hom_K(γ, V) ⊗ γ`, and a continuous matrix model of `γ` has a
finite-dimensional space of intertwiners into `V`. A `K`-finite vector is the finite sum of
its components `E_γ v`.

*(i).* This is Borel–Wallach's remark in 0.2.4 that a finite-dimensional isotypic
subspace lies in `V^∞`, and Knapp's Proposition 8.5. For `f ∈ C_c^∞(G)` the vector
`π(f) v = ∫_G f(g) π(g) v dg` is smooth (Gårding), and `π(f_n) v → v` for an approximate
identity `f_n`, so the Gårding vectors are dense in `V`. `E_γ π(f) v = π(F) v` with
`F(g) = d_γ ∫_K conj χ_γ(k) f(k⁻¹ g) dk` in `C_c^∞(G)`, so `E_γ` maps Gårding vectors to
Gårding vectors. Since `E_γ` is continuous, the smooth vectors in `V(γ)` are dense in the
finite-dimensional, hence closed, space `V(γ)`, and therefore fill it. A `K`-finite vector
is a finite sum of elements of the `V(γ)`, hence smooth. In `smoothVectorsFrechet` a
vector is smooth when all iterated one-parameter derivatives exist and the orbit maps of
the iterates are continuous; vectors whose orbit map is `C^∞`, as Gårding vectors are,
satisfy this.

*Density of `K`-finite vectors in a closed invariant subspace.* Let `W` be closed and
`K`-invariant and `w ∈ W`. For a continuous function `φ` on `K`, `π(φ) w` lies in `W`. An
approximate identity `φ` on `K` gives `π(φ) w` close to `w`. By the Peter–Weyl theorem, `φ`
is a uniform limit of finite sums of matrix coefficients `ψ`, and each `π(ψ) w` is
`K`-finite. For a continuous seminorm `p`, `p(π(φ − ψ) w) ≤ sup |φ − ψ| · sup_k p(π(k) w)`,
and the second supremum is finite because the orbit of `w` is compact. So `W ∩ V_K` is
dense in `W`.

*Analyticity of `K`-finite coefficients.* This is Knapp's Theorem 8.7 (printed p. 210),
applied to the identity component `G⁰`. The closed embedding `R.matrixRealization` maps
`G` into real matrices through the left regular representation `R.regularRealization` of
`𝔸`, in which `†` becomes the transpose (`regularRealization_dagger_eq_star`). Through it
`G⁰` is a closed connected group of real matrices stable under transpose, a linear
connected reductive group in Knapp's sense (printed p. 3), whose fixed group of the Cartan
involution is `K ∩ G⁰` (`unitarySubgroup_matrixRealization`). The restriction of `π` to
`G⁰` is admissible for `K ∩ G⁰`: `G⁰` is open in the Lie group `G`, so `K ∩ G⁰` is an open
subgroup of finite index in the compact group `K`. The trace form `C(X, Y) = Tr(XY)` of
the realization is `Ad(G)`-invariant and invariant under `X ↦ −X†`; it is negative
definite on `𝔨 = {X† = −X}` and positive definite on `𝔭 = {X† = X}`, since
`Tr(X X†) > 0` for `X ≠ 0`. Its Casimir element `Ω` commutes with `π(G)` on smooth
vectors, and so preserves every `V(γ)`. As `V(γ)` is finite-dimensional, `π(Ω)` satisfies a
polynomial there. For `u ∈ V(γ)` and a continuous linear functional `ℓ`, the function
`g ↦ ℓ(π(g) u)` is then annihilated by Knapp's elliptic operator
`∏_j [(Ω − 2Ω_K) + (2c_γ − c_j)]`, which has analytic coefficients, so it is real analytic
on `G⁰`. A `K`-finite vector is a finite sum of such `u`.

*Closure of a submodule.* This is Knapp's Theorem 8.9 (printed p. 212). Let `U` be a
`(𝔤_ℂ, K)`-submodule, `u ∈ U`, and `ℓ` a continuous linear functional vanishing on `U`.
The function `g ↦ ℓ(π(g) u)` is analytic on `G⁰`. Its derivatives at `1` are the values
`ℓ(dπ(D) u)` with `D ∈ U(𝔤_ℂ)` (Knapp (8.10)), and these vanish because `U` is
`dπ`-stable. Since `G⁰` is connected, the function vanishes on `G⁰`. By the Hahn–Banach
theorem on the locally convex space `V`, `π(g) u` lies in the closure of `U` for
`g ∈ G⁰`, so this closure is `G⁰`-invariant. It is `K`-invariant because
`ρ(k) = π(k)` on `U`. The Cartan decomposition `G = K exp 𝔭`
(`Langlands.RealReductive.CartanDecompositionStatement`, proved in the Library by
`Langlands.RealReductive.cartanDecomposition`) gives `G = K G⁰`, so the closure is
`G`-invariant.

*Recovering `U`.* Let `x` be in the Harish-Chandra space and in the closure of `U`. Then
`E_γ x` lies in the closure of `E_γ U`. For `u ∈ U`, `E_γ u` lies in the
finite-dimensional, hence closed, span of the `K`-orbit of `u`, which is contained in `U`
because `U` is `K`-stable; so `E_γ U` is contained in `U ∩ V(γ)`. That space is finite-dimensional, hence
closed, so `E_γ x ∈ U` for every `γ`. As `x` is `K`-finite, it is the finite sum of the
`E_γ x`, so `x ∈ U`.

*(iii).* For a closed `G`-invariant `W`, the subspace `ι⁻¹ W` is `ρ`-stable because
`ρ(k) = π(k)`. It is `dπ`-stable because `dπ(1 ⊗ X) x = lieDerivativeFrechet R π X x` is a
limit of difference quotients in the closed `G`-invariant space `W`, and the `1 ⊗ X` span
`𝔤_ℂ` over `ℂ`. The closure of `W ∩ V_K` is `W` by the density step. For a submodule `U`,
the last two steps give the two assertions. These are Knapp's Corollary 8.10 and its proof
(printed p. 212).

*(ii).* `V ≠ 0` exactly when `V_K ≠ 0`, by density of `V_K`. Then (iii) is an
inclusion-preserving bijection that sends `0` to `0` and `V` to `V_K`, and (ii) follows, as
in Knapp's Corollary 8.11 (printed p. 212).

## Sources and their hypotheses

- Borel–Wallach 0.2.1 (printed p. 2) works with a Lie group `G` with finitely many
  components acting continuously on a locally convex, locally complete Hausdorff space. A
  `FrechetRepresentation` of `G` is such a representation: `G` is closed in `𝔸ˣ`, hence a
  Lie group, and `G/G⁰` is finite because `G = K G⁰` and `K ∩ G⁰` has finite index in the
  compact group `K`. In 0.2.4 (printed p. 3) they set
  `V₀ = V^∞ ∩ V_(K)`, note that "if an isotypic subspace of `K` in `V` is finite
  dimensional, then it is contained in `V^∞`", and conclude that `V₀ = V_(K)` for
  admissible `π`. This is clause (i). Their admissibility asks that all isotypic subspaces
  be finite-dimensional, which is equivalent to `IsAdmissibleLC`.
- Knapp, §VIII.2 (printed p. 207), calls a representation of a linear connected reductive
  group on a Hilbert space admissible if `π(K)` acts by unitary operators and every `K`-type
  has finite multiplicity. Proposition 8.5 (printed p. 208) is clause (i) in that setting.
  Theorem 8.7 (printed p. 210) gives the analyticity of `K`-finite matrix coefficients.
  Theorem 8.9 and Corollaries 8.10 and 8.11 (printed pp. 212–213) give the closure of a
  `𝔤`-invariant subspace of `K`-finite vectors, the correspondence of clause (iii) and the
  equivalence of clause (ii).
- The statement here drops Knapp's three hypotheses. Unitarity of `K` and the Hilbert
  structure serve only to produce orthogonal projections onto `K`-types and orthogonal
  complements, which the projections `E_γ` and the Hahn–Banach theorem replace.
  Connectedness is replaced by working on `G⁰` and using `G = K G⁰`. For disconnected `G`
  a `𝔤`-invariant subspace of `V_K` need not be `K`-invariant, which is why (ii) and (iii)
  use `(𝔤_ℂ, K)`-submodules rather than Knapp's `𝔤`-invariant subspaces. No inner-type or
  `Z(𝔤_ℂ)`-finiteness hypothesis enters: the only central element used is the Casimir
  element of an `Ad(G)`-invariant form, and admissibility supplies the polynomial it
  satisfies on each `V(γ)`.

For actual `GL_n(ℝ)` and Hilbert representations, the Library's
`Langlands.Archimedean.RealSmoothHilbertHarishChandraModuleStatement` (module
`Langlands.Representation.Archimedean.SmoothHarishChandraModuleStatement`, see
[SmoothHarishChandraModuleStatement](../Archimedean/SmoothHarishChandraModuleStatement.md))
asks, for a topologically irreducible admissible representation, for an algebraically
irreducible admissible `(𝔤, K)`-module structure on its smooth `O(n)`-finite vectors. That
is one direction of (ii) for this group, together with the existence of the module. The
statement here is the general Fréchet version. See the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md),
§2.3 and statement S2.3.

## Sources

- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed., Mathematical Surveys and Monographs 67,
  AMS (2000), 0.2.1 (printed p. 2, PDF p. 21) and 0.2.4 (printed p. 3, PDF p. 22).
  Source ID `borel-wallach-2000-continuous-cohomology-2nd-ed`, PDF SHA-256
  `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on
  Examples*, Princeton Mathematical Series 36 (1986), §I.1 (printed p. 3, PDF p. 17), the
  definition of a linear connected reductive group; §VIII.2, printed p. 207 (PDF p. 221),
  the definition of an admissible representation; Proposition 8.5, printed p. 208
  (PDF p. 222); Theorem 8.7 and formula (8.10), printed pp. 210–211 (PDF pp. 224–225);
  Theorem 8.9 and Corollaries 8.10–8.11, printed pp. 212–213 (PDF pp. 226–227). Source ID
  `knapp-1986-representation-theory-semisimple-groups`, PDF SHA-256
  `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
