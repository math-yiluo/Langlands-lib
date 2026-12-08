# Harish-Chandra modules of Fréchet representations

Let `R : RealReductiveGroup 𝔸 G`, `K = R.maximalCompact` with its subspace
topology, and `𝔤_ℂ = R.complexLieAlgebra = ℂ ⊗_ℝ R.lieAlgebra`.
`RealReductiveGroup.IsGKModule R ρ dπ` is an alias for
`R.harishChandraPair.IsGKModule ρ dπ`. It applies to a representation of `K`
and a complex Lie algebra action of `𝔤_ℂ` on any complex vector space. The
pair predicate expresses local `K`-finiteness, continuity of the scalar
orbit maps, differential compatibility along the pair's tangent curves,
and covariance under `Ad(K)`. These are the Library's formulation of the
conditions in Borel–Wallach 0.2.5 and Knapp–Vogan (1.86). See
[HarishChandraPair](../Archimedean/HarishChandraPair.md).

For `π : FrechetRepresentation G` on `V = π.Space`, `harishChandraSpace R π`
is the submodule `V_K ∩ V^∞` of Borel–Wallach 0.2.4.
`FrechetRepresentation.linearRepresentation` composes `π.action` with
`ContinuousLinearMap.toLinearMapRingHom.toMonoidHom`, using the formula of
`Langlands.Archimedean.linearRepresentation` on the Fréchet carrier. The
`K`-finite submodule `V_K` is `Langlands.Archimedean.kFiniteVectors` of
that linear representation for `R.maximalCompact`. Its vectors have
finite-dimensional complex `K`-orbit span. The other factor is
`smoothVectorsFrechet R π`. The lemma `mem_harishChandraSpace_iff` expresses
membership as the conjunction of these two conditions. A Hilbert
representation uses the same definitions through
`HilbertRepresentation.toFrechet`, which keeps its carrier and action. See
[StandardModule](../Archimedean/StandardModule.md) and
[SmoothVectors](SmoothVectors.md).

`IsHarishChandraModuleOf R π ρ dπ` specifies the associated module of
Borel–Wallach 0.2.4–0.2.6. The actions are supplied on `harishChandraSpace R π`.
After inclusion into `V`, `ρ(k)v` must equal `π(k)v` for each `k : K`, and
`dπ(1 ⊗ X)v` must equal `lieDerivativeFrechet R π X v` for each
`X : R.lieAlgebra`. Smoothness ensures that this one-parameter derivative
exists. The last condition is `R.IsGKModule ρ dπ`. The first two conditions
determine both actions because subspace inclusion is injective and the
elements `1 ⊗ X` span `𝔤_ℂ` over `ℂ`.

The predicate takes the actions as arguments so that their existence can
be asserted in `HarishChandraModuleExistsStatement`. Constructing them
requires proving that the action of `K` and the real derivatives preserve
`V_K ∩ V^∞`, that the derivatives depend real-linearly on `X` and respect
the Lie bracket, and that the module conditions hold. For real-linearity,
Knapp's orbit-map argument identifies the directional derivative with the
value at `X` of the differential of `Y ↦ π(exp Y)v` at zero. The design
records the existence statement in WP4. See the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md).

For actual `GL_n(ℝ)`, the Library's
`Langlands.Archimedean.RealSmoothHilbertHarishChandraModuleStatement` is
an existence statement for jointly continuous, topologically irreducible,
`O(n)`-admissible Hilbert representations, with `n = r + 1`. Its
`smoothHilbertKFinite` is the submodule of `O(n)`-finite vectors inside the
genuine smooth carrier. `IsRealGKModule` expresses the module conditions
for this matrix group, and `IsSmoothGKIntertwiner` on the inclusion into
the smooth carrier compares the compact action and the derivatives in real
directions. The conclusion also requires algebraic irreducibility and
admissibility. See
[SmoothHarishChandraModuleStatement](../Archimedean/SmoothHarishChandraModuleStatement.md).

## Sources

- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed. (2000), 0.2.3–0.2.6,
  printed pp. 3–4 (PDF pp. 22–23), for the smooth vectors, their
  `K`-finite part, and its `(𝔤, K)`-module structure.
  Source ID `borel-wallach-2000-continuous-cohomology-2nd-ed`, PDF SHA-256
  `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
- A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary
  Representations* (1995), (1.86), printed p. 75 (PDF p. 97), for the
  `(𝔤, K)`-module axioms. Source ID `knapp-vogan-1995-cohomological-induction`,
  PDF SHA-256 `c41bc01a21f09a611f033a502dcdc3eceb34f4c854c274dbf3bfc7a8bc84d824`.
- A. W. Knapp, *Representation Theory of Semisimple Groups* (1986),
  §III.3, (3.8a–b), printed pp. 51–52 (PDF pp. 65–66), for the derivative
  on smooth vectors, and §VIII.2, printed p. 205 (PDF p. 219), for the
  finite-dimensional orbit span. Source ID
  `knapp-1986-representation-theory-semisimple-groups`, PDF SHA-256
  `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
