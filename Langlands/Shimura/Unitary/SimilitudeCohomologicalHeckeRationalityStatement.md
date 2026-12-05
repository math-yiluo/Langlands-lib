# Rational Hecke structures on cohomological finite parts of the Harris similitude group

This file states `SimilitudeCohomologicalHeckeRationalityStatement` and does not prove it.

## Setting

The setting is that of `SimilitudeCohomologicalRationalityStatement` (module
`Langlands.Shimura.Unitary.SimilitudeCohomologicalRationalityStatement`). `D :
CentralSimpleUnitaryData E F A n` is a central simple unitary datum over the CM extension
`F / E`, `C` are Harris signature charts of `D.toSecondKindInvolution` for a CM type `Φ`, `GG` is
the similitude group of `D.rationalInvolution` over `ℚ`, `(𝔤, K_∞) = D.archimedeanPair C` is its
archimedean pair, and `𝒜(GG) = D.automorphicForms C` are its automorphic forms with the actions
`D.automorphicKAction C`, `D.automorphicLie C` and `D.automorphicFiniteAction C`.

`GG(𝔸_f) = D.rationalInvolution.FiniteAdelicPoints` is a topological group; its
`IsTopologicalGroup` instance (module `Langlands.Shimura.Unitary.Adelic`) needs `A` finite over
`ℚ`, which the statement supplies by `D.finite_rat` (module
`Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels`). For a compact open subgroup
`U : CompactOpenLevel GG(𝔸_f)`, `π_f^U = fixedVectors πf U.subgroup` and
`LevelHecke.heckeOperator πf U U g` is the double coset operator
`[U g U] v = ∑_{k ∈ U / (U ∩ g U g⁻¹)} π_f(k g) v` on `π_f^U` (module
`Langlands.Shimura.LevelHecke`).

## Statement

The hypotheses are exactly those of `SimilitudeCohomologicalRationalityStatement`:

* `A` is a division algebra (`D.IsDivision`);
* `K₀` is a number field with an embedding `j₀ : K₀ → ℂ`, and `ρ₀` an algebraic representation
  of `D.rationalInvolution.baseChange K₀` on a finite-dimensional `K₀`-vector space `W` that is
  absolutely irreducible (irreducible on `K̄₀ ⊗_{K₀} W`);
* `(ρ_∞, π_∞)` is an irreducible `(𝔤, K_∞)`-module on `V_∞ : Type`, and `π_f` an irreducible
  admissible representation of `GG(𝔸_f)` on a complex vector space `V_f : Type`;
* `Ξ : V_∞ ⊗_ℂ V_f → 𝒜(GG)` is injective and intertwines `ρ_∞(k) ⊗ 1`, `π_∞(x) ⊗ 1` and
  `1 ⊗ π_f(h)` with `R(k)`, `R(x)` and `R(h)` for `k ∈ K_∞`, `x ∈ 𝔤_ℂ`, `h ∈ GG(𝔸_f)`;
* for some `i`, `H^i(𝔤, K_∞; π_∞ ⊗ ξ) ≠ 0`, where `ξ = ℂ ⊗_{K₀,j₀} W` with the actions
  `D.coefficientKRepresentation C ρ₀` and `D.coefficientLie ρ₀`
  (`(D.archimedeanPair C).tensorCohomology`).

The conclusion: for every compact open subgroup `U ⊆ GG(𝔸_f)` there exist

* a finite-dimensional `K₀`-vector space `M : Type`,
* `K₀`-linear operators `T g : M → M` for `g ∈ GG(𝔸_f)`,
* an injective `ℂ`-linear map `ι : π_f^U → ℂ ⊗_{K₀} M`, where `ℂ` is a `K₀`-algebra through
  `j₀`,

such that `ι([U g U] v) = (1 ⊗ T g)(ι v)` for all `g ∈ GG(𝔸_f)` and `v ∈ π_f^U`, where
`1 ⊗ T g = LinearMap.baseChange ℂ (T g)`. No relation among the `T g` is required. When
`π_f^U = 0` the conclusion holds with `M = 0`.

## Mathematical content and source

**The Betti witness.** Let `X = GG(ℝ) / K_∞` and, for a compact open `U' ⊆ GG(𝔸_f)`, let
`S_{U'} = GG(ℚ) \ (X × GG(𝔸_f) / U')`. When `U'` is sufficiently small, so that `S_{U'}` is
smooth, the action of `GG(ℚ)` on `W` through `ρ₀` defines a local system `𝒱_{K₀}` of
`K₀`-vector spaces on `S_{U'}` (Kottwitz, *On the λ-adic representations associated to some
simple Shimura varieties*, Invent. Math. 108 (1992), §1, printed pp. 654–655). At an arbitrary
level this construction need not descend: a central element such as `−1` can lie in `U`, fix
every point of `X × GG(𝔸_f) / U` and act on `W` by `−1`. Let
`H^i(S̃, 𝒱_{K₀}) = lim_{U'} H^i(S_{U'}, 𝒱_{K₀})` be the direct limit over sufficiently small
levels. `GG(𝔸_f)` acts on it `K₀`-linearly through the Hecke correspondences. For an arbitrary
compact open `U` take

* `M = H^i(S̃, 𝒱_{K₀})^U`. This equals `H^i(S_{U'}, 𝒱_{K₀})^{U / U'}` for any sufficiently small
  open subgroup `U'` normal in `U`, which exists because a small open subgroup of the compact
  group `U` has only finitely many `U`-conjugates. So `M` is finite-dimensional.
* `T g = ∑_{k ∈ U / (U ∩ g U g⁻¹)} k g`, acting on the tower and preserving `U`-invariants. This
  is the same summation convention as `LevelHecke.heckeOperator`.

**The spectral comparison.** Let `A_G ≅ ℝ_{>0}` be the positive real scalars in the centre of
`GG(ℝ)`. They lie in `K_∞`, act trivially on `𝔤 / 𝔨` by the adjoint action, and act on `ξ` by a
character `χ_ξ`. Relative cochains `Hom_{K_∞}(∧^•(𝔤/𝔨), 𝒜 ⊗ ξ)` therefore take values in
`(𝒜 ⊗ ξ)^{A_G} = 𝒜_χ ⊗ ξ`. Here `𝒜_χ` is the space of automorphic forms on which `A_G` acts by
exactly `χ = χ_ξ⁻¹`. This restriction matters: the full space of automorphic forms is not
semisimple under `A_G`. For the multiplier `ν`, the span of `1` and `log |ν(g)|_𝔸` is a
non-split extension. Matsushima's formula (Borel–Wallach VII.5.2, in the form recalled by
Kottwitz 1992, printed p. 655) identifies `ℂ ⊗_{K₀} H^i(S̃, 𝒱_{K₀})` with
`H^i(𝔤, K_∞; 𝒜_χ ⊗ ξ)`, compatibly with `GG(𝔸_f)`. Multiplying by a power of `|ν|_𝔸` turns
`𝒜_χ` into automorphic forms on `GG(ℚ) A_G \ GG(𝔸)`. This quotient is compact when `A` is a
division algebra, so `𝒜_χ` is a direct sum of irreducible
`(𝔤, K_∞) × GG(𝔸_f)`-modules with finite multiplicities.

`A_G` is central in `K_∞`, so it acts on the irreducible `(𝔤, K_∞)`-module `V_∞` by a character.
Since `H^i(𝔤, K_∞; π_∞ ⊗ ξ) ≠ 0`, `A_G` must act trivially on `π_∞ ⊗ ξ`, so this character is
`χ`. Hence `Ξ` maps into `𝒜_χ`, and its image is a direct summand there. Taking `U`-invariants
commutes with relative cohomology, so

`H^i(𝔤, K_∞; π_∞ ⊗ ξ) ⊗ π_f^U → H^i(𝔤, K_∞; 𝒜_χ ⊗ ξ)^U ≅ ℂ ⊗_{K₀} M`

is injective and compatible with the double coset operators. For a fixed nonzero class
`c ∈ H^i(𝔤, K_∞; π_∞ ⊗ ξ)`, `ι(v)` is the image of `c ⊗ v`.

**Source.** Clozel, *Motifs et formes automorphes: applications du principe de fonctorialité*,
in *Automorphic Forms, Shimura Varieties, and L-functions*, Vol. I (1990), printed p. 122:

* the coefficient system is defined over its field of rationality `E`;
* so the Betti cohomology `H^•_B(S_K, 𝒱)` and its limit `H^•_B(S̃, 𝒱)` are defined over `E`,
  with `H^•(S̃, 𝒱) = H^•_B(S̃, 𝒱_E) ⊗_E ℂ`;
* the action of `G(𝔸_f)` by Hecke correspondences preserves this `E`-structure.

In the proof of Proposition 3.16 (printed pp. 122–123), `T_E = H^•_B(S̃, 𝒱_E)^K` is the `E`-model
of the ambient module over the Hecke algebra `C_c^∞(G(𝔸_f) // K)`. By Burnside's theorem `W^K` is
obtained by extension of scalars from an irreducible subquotient of `T_E ⊗_E ℚ̄`. That
subquotient is definable over a finite extension `E'` of `E`. The Remark after the proof points
out that this does not descend a given embedding of `W` to `H^•_B(S̃, 𝒱_E) ⊗_E E'`. The present
statement asks for neither a descent of the embedded subspace nor a model over `E'`. It asks for
a Hecke-compatible embedding of `π_f^U` into the scalar extension of the ambient `K₀`-space. In
the cocompact case this embedding comes from the Matsushima summand and a nonzero cohomology
class, as above.

**Use.** Combine this statement with a linear-algebra fact: an irreducible smooth complex
representation whose nonzero `U`-fixed space embeds, compatibly with every `[U g U]`, into
`ℂ ⊗_{K₀} M` for a finite-dimensional `K₀`-space `M` with `K₀`-linear operators has a model over
a number field containing `K₀`. Applying both at a level `U` with `π_f^U ≠ 0` gives the
conclusion of `SimilitudeCohomologicalRationalityStatement`.
