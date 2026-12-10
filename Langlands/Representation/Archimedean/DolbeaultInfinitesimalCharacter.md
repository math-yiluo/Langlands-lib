# The infinitesimal character on the `𝔭⁻`-invariants and the Dolbeault index: the proof

Lean module: `Langlands.Representation.Archimedean.DolbeaultInfinitesimalCharacter`. It proves
`Langlands.Archimedean.dolbeaultInfinitesimalCharacter : DolbeaultInfinitesimalCharacterStatement`
(statement and notation in `DolbeaultInfinitesimalCharacterStatement.md`). Part (b) is reduced
to `DolbeaultVanishingStatement` by `dolbeaultInfinitesimalCharacter_of_vanishing`, and the
theorem applies this reduction to `dolbeaultVanishing` (module `DolbeaultVanishing`). The other
input is `HermitianGrading.exists_isCentreKPart` (module `HermitianCentreDecomposition`): every
central `K`-fixed `z ∈ U(𝔤)` has a `u ∈ U(𝔨)` with `IsCentreKPart z u`.

## Notation

`ι : U(𝔨) → U(𝔤)` is `envelopingKInclusion`, `U(𝔤) 𝔭⁻` is `minusLeftIdeal` (the left ideal
spanned by the products `x Y` with `Y ∈ 𝔭⁻`), and for a representation `π` of a Lie algebra
`x_π` denotes the image of an element `x` of the enveloping algebra under
`UniversalEnvelopingAlgebra.lift ℂ π`. `IsCentreKPart z u` says that `u` is central in `U(𝔨)`,
fixed by `K`, and `z − ι(u) ∈ U(𝔤) 𝔭⁻`.

## Auxiliary results (namespace `HermitianGrading`)

- `apply_lift_envelopingKInclusion`: if `j : E → F` satisfies `j(σ(X) e) = πF(X) j(e)` for
  `X ∈ 𝔨`, then `j(u_σ e) = ι(u)_{πF} j(e)` for every `u ∈ U(𝔨)`. Induction on `u` over scalars,
  generators `X ∈ 𝔨` (where `ι(X) = X` by `envelopingKInclusion_ι` and the claim is the
  hypothesis), products and sums (`InfinitesimalCharacter.envInduction`).
- `lift_apply_eq_zero_of_mem_minusLeftIdeal`: if `πF(Y) j(e) = 0` for all `Y ∈ 𝔭⁻` and `e ∈ E`,
  then `x_{πF} j(e) = 0` for every `x ∈ U(𝔤) 𝔭⁻`. Induction over the spanning set: a product
  `x Y` acts on `j(e)` by `x_{πF}(πF(Y) j(e)) = 0`, and the set of such `x` is closed under sums
  and left multiplication.
- `lift_eq_smul_of_sub_mem` (part (a)): if moreover `j` is injective, `z_{πF} = χ · 1` and
  `z − ι(u) ∈ U(𝔤) 𝔭⁻`, then `u_σ = χ · 1`. By the previous result
  `z_{πF} j(e) = ι(u)_{πF} j(e)`, that is `χ j(e) = j(u_σ e)` by the first result; as
  `χ j(e) = j(χ e)` and `j` is injective, `u_σ e = χ e`.

## The proof

Part (a) is `lift_eq_smul_of_sub_mem`. For part (b), let `z` be central and `K`-fixed with
`z_{πF} = χ · 1`, and let `z_V − χ` be bijective.

1. `exists_isCentreKPart` gives `u` with `IsCentreKPart z u`; in particular
   `z − ι(u) ∈ U(𝔤) 𝔭⁻`.
2. Part (a) gives `u_σ = χ · 1`.
3. `DolbeaultVanishingStatement`, applied to `z`, `u` and `μ = χ` with the compatibility of `σK`
   and `σ`, the covariance of `V` and the bijectivity of `z_V − χ`, gives the vanishing of every
   `H^q(C^•(V; E))` and `I(V; E) = 0` when every `C^q(V; E)` is finite-dimensional.

Neither the centrality nor the `K`-invariance of `u` is used in part (a); they are hypotheses of
`DolbeaultVanishingStatement` and are supplied by `IsCentreKPart z u`.

## Relation to the literature

Part (a) is the argument of the Casselman–Osborne theorem for the parabolic subalgebra
`𝔨 ⊕ 𝔭⁻` with abelian nilradical `𝔭⁻` (Knapp–Vogan, Theorem 4.149) in degree `0`, where it
reduces to the observation that `U(𝔤) 𝔭⁻` kills the `𝔭⁻`-invariants. Part (b) combines it with
`dolbeaultVanishing`, the proof of `DolbeaultVanishingStatement`: the cohomology and the index
vanish when the shift by the central element is bijective. The analogous statement for the
spinorial Dirac index is its infinitesimal-character support in Labesse, §2, Proposition 2
(printed pp. 609–610), for irreducible `π` and `γ`. The sources are cited in
`DolbeaultInfinitesimalCharacterStatement.md`.
