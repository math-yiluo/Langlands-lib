# Cohomological automorphic representations of the Harris similitude group

The module `Langlands.Shimura.Unitary.SimilitudeCohomologicalForms` defines the predicate
`IsCohomologicalAutomorphicFinitePart D C j πf ρ i`, an embedding and cohomology condition on a
representation `πf` of the finite adelic points of the Harris similitude group `GG`: there is an
irreducible `(𝔤, K_∞)`-module `π_∞` with nonzero `(𝔤, K_∞)`-cohomology in degree `i` with
coefficients in `ρ` such that `π_∞ ⊗ π_{f,ℂ}` embeds equivariantly into the automorphic forms on
`GG`. The predicate makes no admissibility, irreducibility or nonvanishing assumption on `πf`
and no finiteness or irreducibility assumption on `ρ`, it names no level, and it allows `A` to
be a matrix algebra. Only in Kottwitz's setting, where `A` is a division algebra
(`D.IsDivision`, module `Langlands.Shimura.Unitary.DivisionCondition`) and the Shimura varieties
are compact, for a nonzero finite part `π_{f,ℂ}` that is irreducible, and in the signature range
of the statements that use it, does it say that the term of Matsushima's formula indexed by `π_∞`
is nonzero in degree `i`; the multiplicity space at a compact open level `K` is then nonzero only
when `πf` has a nonzero `K`-fixed vector (see *Relation to the literature*).

## Setting

The variables are those of `CentralSimpleUnitaryData` (module
`Langlands.Shimura.Unitary.CMData`): `D : CentralSimpleUnitaryData E K A n` and Harris's charts
`C`. `GG` is the similitude group of `σ = D.rationalInvolution`, with `GG(ℝ) = σ.Points ℝ` and
`GG(𝔸_f) = σ.FiniteAdelicPoints` (Kottwitz 1992, §1, printed p. 654). The module uses:

- the pair data `D.archimedeanPair C : HarishChandraPair K_∞ 𝔤_ℂ` (module
  `Langlands.Shimura.Unitary.SimilitudeHarishChandraPair`): `𝔤_ℂ = D.complexLieAlgebra`,
  `K_∞ = D.archimedeanCentralizer C`, `𝔨_ℂ`, the action `Ad(k) ⊗ 1` and the tangent relation of
  `K_∞`;
- the automorphic forms `𝒜(GG) = D.automorphicForms C` (module
  `Langlands.Shimura.Unitary.SimilitudeAutomorphicForms`), with the action
  `D.automorphicLie C` of `𝔤_ℂ` by derivatives of right translation, the action
  `D.automorphicKAction C` of `K_∞` and the action `D.automorphicFiniteAction C` of `GG(𝔸_f)`
  by right translation;
- the coefficient system `ξ = ℂ ⊗_L W` of an algebraic representation
  `ρ : (σ.baseChange L).AlgebraicRepresentation W` (module
  `Langlands.Shimura.Unitary.SimilitudeCoefficientModule`), with the action
  `D.coefficientRepresentation ρ` of `GG(ℝ)` and the action `D.coefficientLie ρ` of `𝔤_ℂ` by
  the differential of `ρ`;
- from the module `Langlands.Representation.Archimedean.HarishChandraPair`: for pair data `P`,
  the `(𝔤, K)`-module condition `P.IsGKModule ρ π`, and the relative cohomology
  `P.tensorCohomology ρ π σK σ q` of the tensor product, computed from the cochains
  `P.cochains`, the relative cochains `relativeCochains` of `(𝔤, 𝔨)` (module
  `Langlands.Representation.Archimedean.RelativeLieCohomology`) that are moreover
  `K`-equivariant; from `Langlands.Representation.Archimedean.GKModule`: irreducibility
  `IsIrreducibleGKModule ρ π` (nonzero, with no subspace other than `0` and the whole space
  stable under `K` and `𝔤`).

## Definitions and results

- `D.coefficientKRepresentation C ρ : Representation ℂ K_∞ (ℂ ⊗_L W)` is the restriction of
  `D.coefficientRepresentation ρ` to `K_∞` (`coefficientKRepresentation_apply`).
- `coefficientKRepresentation_coefficientLie`: `ξ(k)(dρ(x) y) = dρ(Ad(k) x)(ξ(k) y)` for
  `k ∈ K_∞`, `x ∈ 𝔤_ℂ`, the compatibility of a `(𝔤, K)`-module, from
  `coefficientRepresentation_coefficientLie`.
- `automorphicKAction_automorphicLie_apply`: `k · R(x) φ = R(Ad(k) x)(k · φ)` for
  `k ∈ K_∞`, `x ∈ 𝔤_ℂ` and `φ ∈ 𝒜(GG)`, from `automorphicKAction_automorphicLie`.
- `IsCohomologicalAutomorphicFinitePart D C j πf ρ i`, for a field `L` with `[Algebra ℚ L]`,
  a ring homomorphism `j : L →+* ℂ`, a representation
  `πf : Representation L σ.FiniteAdelicPoints V`, an algebraic representation
  `ρ : (σ.baseChange L).AlgebraicRepresentation W` and `i : ℕ`. With `ℂ` made an `L`-algebra
  through `j`, it says: there are a complex vector space `V_∞` (in `Type`), an action
  `ρ_∞` of `K_∞` and a Lie algebra homomorphism `π_∞ : 𝔤_ℂ → End_ℂ(V_∞)` such that
  1. `(ρ_∞, π_∞)` is a `(𝔤, K_∞)`-module for `D.archimedeanPair C` (`IsGKModule`): every vector
     is `K_∞`-finite, matrix coefficients are continuous on `K_∞`, the derivative of the
     `K_∞`-action along every tangent curve is the action of its tangent vector, and
     `ρ_∞(k) π_∞(x) = π_∞(Ad(k) x) ρ_∞(k)`;
  2. it is irreducible (`IsIrreducibleGKModule`);
  3. there is an injective complex linear map `Ψ : V_∞ ⊗_ℂ (ℂ ⊗_{L,j} V) → 𝒜(GG)` with
     `Ψ ∘ (ρ_∞(k) ⊗ 1) = k · Ψ` for `k ∈ K_∞`, `Ψ ∘ (π_∞(x) ⊗ 1) = R(x) ∘ Ψ` for `x ∈ 𝔤_ℂ`,
     and `Ψ ∘ (1 ⊗ πf(h)_ℂ) = h · Ψ` for `h ∈ GG(𝔸_f)`, where `πf(h)_ℂ` is the base change of
     `πf(h)` to `ℂ` along `j`;
  4. `H^i(𝔤, K_∞; π_∞ ⊗ ξ)` is nonzero (`Nontrivial`), where `K_∞` acts on `V_∞ ⊗ ξ` by
     `ρ_∞(k) ⊗ ξ(k)` and `x ∈ 𝔤_ℂ` by `π_∞(x) ⊗ 1 + 1 ⊗ dρ(x)`.

## Relation to the literature

**Relative cohomology.** Vogan–Zuckerman (1984, Definition 3.1, printed p. 63) define the
relative Lie algebra cohomology `H^*(𝔤, 𝔨; X)` of a `𝔤`-module `X` by the complex
`Hom_𝔨(Λ^* 𝔭, X)`, identified with a subcomplex of the Chevalley–Eilenberg complex
`Hom(Λ^* 𝔤, X)`. The cochains of the generic module `HarishChandraPair` are the alternating
maps on `𝔤` that vanish when one argument lies in `𝔨` and are `𝔨`-equivariant, which is
`Hom_𝔨(Λ^*(𝔤/𝔨), X)`, and that are moreover equivariant under the whole group `K`, giving the
complex `Hom_K(Λ^*(𝔤/𝔨), X)`. This is the cochain model of the relative cohomology
`H^*(𝔤, K; X)` of Borel–Wallach (I.5.1, printed p. 16), stated there for a Lie group with
finitely many components and a maximal compact subgroup `K`, where
`H^*(𝔤, K; X) = H^*(𝔤, 𝔨; X)^{K/K°}`; it is the cohomology in Matsushima's formula. The
definition here uses the same model for the pair `(𝔤, K_∞)`, whose group `K_∞` contains the real
scalars and is not compact. The definition imposes full `K_∞`-equivariance, as the cochain
model does. The extra condition matters for disconnected pairs in general: for a
`(𝔤, K)`-module and connected `K`, `K`-equivariance follows from `𝔨`-equivariance. Harris's
`K_∞` is connected (for `n ≥ 1`). An element commuting with `h₀(i)` preserves its two
eigenspaces at each real place, and each diagonal block `B` satisfies `B B* = c` for the common
multiplier `c`, with `B*` the adjoint for the definite hermitian form on that eigenspace. Hence
`c > 0`, and rescaling by `c^{-1/2}` identifies `K_∞` with the product of `ℝ_{>0}` and the
groups `U(p_τ) × U(n − p_τ)` over the real places `τ`, where `(p_τ, n − p_τ)` is the signature
at `τ`; this product is connected. The identification is not formalized.

**Matsushima's formula.** Kottwitz (1992, §1, printed p. 654) takes a *division* algebra (his `D`,
here `A`) with centre the CM field (his `F`, here the field `K` of `D`, not a level), of dimension
`n²` over it, with an involution of the second kind, and `G` its similitude group (here `GG`); his
introduction (printed p. 653) notes that the resulting Shimura varieties are compact. He works
with a compact open subgroup `K` of `G(𝔸_f)`, small enough that the Shimura variety `S_K` is
smooth. On printed p. 655 he takes a number field `L`, a representation `ξ` of `G` on a
finite-dimensional `L`-vector space, irreducible over `L̄`, and an admissible representation `π_f`
of `G(𝔸_f)` on an `L`-vector space, irreducible over `L̄`, and writes
`W^i(π_f) = Hom_{𝓗_K}(π_f^K, H^i(S_K(ℂ), 𝓕))`, with `π_f^K` the `K`-invariants of `π_f`. For an
embedding `L → ℂ`, Matsushima's formula (Borel–Wallach VII.5.2, printed p. 148, in VII §5, whose
discrete subgroup `Γ` is cocompact; as cited by Kottwitz) gives

```text
W^i(π_f) ⊗ ℂ ≅ ⊕_{π_∞} m(π_{f,ℂ} ⊗ π_∞) H^i(𝔤, K_∞; π_∞ ⊗ ξ_ℂ),
```

with the sum over the irreducible admissible representations `π_∞` of `G(ℝ)`, where `m(π)` is the
multiplicity of `π` in the automorphic forms on `G(ℚ)\G(𝔸)` transforming under the centre of
`G(𝔸)` by the central character of `π`.

This isomorphism is for a level `K` with `π_f^K ≠ 0`. Kottwitz's display leaves the condition
implicit; his normalization `tr π_f^K(f^∞) = 1` in the next paragraph presupposes it. If
`π_f^K = 0`, then `W^i(π_f) = 0` by definition, while the right-hand side does not involve `K`
and can be nonzero. For example, let `χ` be a character of finite order of `𝔸_f^×` that is
trivial on `ℚ^×`, and `c` the similitude multiplier (printed p. 654). Then `g ↦ χ(c(g_f))` is an
automorphic form, the character `π_f = χ ∘ c` with the trivial `π_∞` and trivial coefficients
gives the term `H^0(𝔤, K_∞; ℂ) = ℂ` on the right, and `π_f^K = 0` at every level `K` on which
`χ ∘ c` is nontrivial.

The formula also needs the division hypothesis, which `CentralSimpleUnitaryData` and the signature
charts do not imply: they allow matrix algebras, whose Shimura varieties can be noncompact, and
then the formula in this form fails. For example, take `E = ℚ`, the CM field `ℚ(i)`,
`A = M₃(ℚ(i))`, and the involution adjoint to the hermitian form `diag(1, 1, −1)`, of signature
`(2, 1)`, so that `n = 3` and every element of `GG(ℝ)` has positive multiplier. The vector
`(1, 0, 1)` is isotropic, so the adjoint group has rational unipotent elements other than `1`, and
by the compactness criterion of Borel–Harish-Chandra (1962, Theorem 11.8, printed p. 529) the
connected components of `S_K`, quotients of the two-dimensional complex ball by arithmetic
subgroups, are not compact. At a level where they are manifolds, their cohomology in the top
degree `4` vanishes, so `W^4 = 0` for trivial `π_f` and trivial coefficients. On the other side,
the constant functions are automorphic forms on which the trivial `π_∞` and the trivial `π_f` act,
fixed at every level, and `H^4(𝔤, K_∞; ℂ) = ℂ`: with trivial coefficients the differential of the
relative complex vanishes because `[𝔭, 𝔭] ⊆ 𝔨`, and `K_∞` acts trivially on the line `Λ^4 𝔭` (the
real scalars act trivially on `𝔭`, and the rest of `K_∞` is compact and connected). So the term of
the right-hand side indexed by the trivial representation is nonzero in degree `4` while
`W^4 = 0`.

The predicate is an embedding and cohomology condition with a broader domain than this formula,
and it names no level. It does not ask `A` to be a division algebra, `L` to be a number field,
`πf` to be admissible, irreducible or nonzero, or `W` to be finite-dimensional and `ρ` absolutely
irreducible, and `𝒜(GG)` is not cut down by a central character. If `V = 0`, the source of `Ψ` is
zero, `Ψ = 0` satisfies condition 3, and the predicate only asks for an irreducible
`(𝔤, K_∞)`-module with nonzero cohomology in degree `i` with coefficients in `ξ`; then no
automorphic representation is involved. Even for `V ≠ 0` it says nothing about vectors of `πf`
fixed by a given compact open subgroup. Statements that use the predicate must provide separately
a nonzero vector of `πf` fixed by the level at which the multiplicity space is formed.

The Matsushima reading is limited to nonzero irreducible complex finite parts in Kottwitz's
setting. Suppose `D.IsDivision` holds (so the Shimura varieties are compact), `L` is a number
field, `πf` is admissible and irreducible over `L̄`, `W` is finite-dimensional, `ρ` is irreducible
over `L̄`, `V ≠ 0`, and `π_{f,ℂ}` is irreducible (which follows from the absolute irreducibility
of the admissible `πf`). What `Ψ` gives directly is its image: a subspace of `𝒜(GG)`, stable under
`𝔤_ℂ`, `K_∞` and `GG(𝔸_f)`, isomorphic as a `(𝔤, K_∞)`-module and `GG(𝔸_f)`-representation to
`π_∞ ⊗ π_{f,ℂ}`. The real centre lies in `K_∞` and the finite centre in `GG(𝔸_f)`, and both act on
the image by scalars (Schur's lemma), so the image lies in the automorphic forms transforming by a
central character.

The passage to the full real group needs a range of signatures. Under the hypothesis of the
statements that use the predicate (`n ≥ 3`, or a real place other than the distinguished one), the
multiplier of every element of `GG(ℝ)` is positive: by the charts `C`, the hermitian form `J` has
signature `(n − 1, 1)` at the distinguished place and `(n, 0)` at the others, and `g* J g = c J`
with `c < 0` would exchange the two parts of the signature, which is possible only for `(1, 1)`.
Then `GG(ℝ)` is the product of `ℝ_{>0}` and the connected groups `U(p_τ, n − p_τ)`, hence
connected, and, by Harish-Chandra's theory, `π_∞` is the `(𝔤, K_∞)`-module of an irreducible
admissible representation of `GG(ℝ)`. With these identifications `m(π_{f,ℂ} ⊗ π_∞) ≥ 1`, and the
predicate says that the term of the formula indexed by `π_∞` is nonzero in degree `i`; by the
formula, `W^i(πf) ≠ 0` at every level `K` as above with `πf^K ≠ 0`. None of these identifications
is formalized. In the excluded case `n = 2`, `E = ℚ`, the signature is `(1, 1)` and `GG(ℝ)` has
elements of multiplier `−1` (the swap of two basis vectors on which the form is `diag(1, −1)`),
which `K_∞` does not meet. Conjugation by such an element can send an irreducible
`(𝔤, K_∞)`-module to a non-isomorphic one (it exchanges the holomorphic and antiholomorphic
discrete series), so `π_∞` itself need not extend to `GG(ℝ)`; the passage through the index-two
subgroup of positive multiplier is not treated here.

## Scope

The predicate does not require `(ξ(k), dρ)` to satisfy `IsGKModule` for `D.archimedeanPair C`:
the module `SimilitudeCoefficientModule` provides the two actions and their compatibility, but
not the derivative of the action of `K_∞` along tangent curves, and
`HarishChandraPair.tensorCohomology` is defined for any pair of actions. The module does not
prove that the automorphic forms satisfy the continuity and derivative conditions of a
`(𝔤, K_∞)`-module. No statement of Matsushima, Borel–Wallach or Kottwitz is proved here.
