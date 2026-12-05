# Inputs of the Matsushima comparison on the Harris CM tower

Module `Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInputs`.

The Library statement `CMHarrisLambdaCohomologyMatsushimaStatement` (module
`HarrisTaylorCMKottwitzMatsushimaStatement`) concerns the Library's CM Shimura varieties of
Harris's signature. If `A` is a division algebra and the coefficient representation `ρ` is
absolutely irreducible of regular highest weight, it passes from a nonzero `λ`-adic cohomology
`H^i(S_U ×_F F̄, W)_λ` of a level `U` to an irreducible admissible unitarizable
`(𝔰𝔩_n(ℂ), S(U(n - 1) × U(1)))`-module `X` and an irreducible representation `F` of `𝔰𝔩_n(ℂ)`
of regular highest weight with `H^i(𝔰𝔩_n(ℂ), 𝔨; X ⊗ F) ≠ 0`. Its Markdown page describes the
route: comparison with the cohomology of the complex points, Matsushima's formula, and the
reduction from the unitary similitude group to `SU(n - 1, 1)`.

This module states the inputs of that route as four `Prop`-valued definitions on the actual
objects of the Library and proves that together they give the statement. The four inputs are:

1. the complex uniformization of the tower (`CMHarrisComplexUniformizationStatement`);
2. the comparison of the `λ`-adic cohomology with the Betti cohomology of the uniformized
   complex points (`CMHarrisLambdaBettiComparisonStatement`);
3. the nonvanishing consequence of Matsushima's formula (`CMHarrisBettiMatsushimaStatement`);
4. the reduction of the `(𝔤, K_∞)`-cohomology to `SU(n - 1, 1)`
   (`CMHarrisMatsushimaRealReductionStatement`).

This module states the four inputs. The theorem `cmHarrisLambdaCohomologyMatsushima_of_inputs`
derives `CMHarrisLambdaCohomologyMatsushimaStatement` assuming them.

The Betti side uses the objects of `HarrisTaylorCMBettiCohomology`. These are the complex
Shimura variety `Sh_U(ℂ) = G(ℚ) \ (X × G(𝔸_f)) / U` (`cmHarrisComplexPoints`), the sheaf `𝒲` of
`K`-vector spaces attached to `W` (`cmHarrisLocalSystem`), its cohomology
`H^i(Sh_U(ℂ), 𝒲)` (`cmHarrisBettiCohomology`), and for an embedding `K → ℂ` the representation
`W_ℂ = ℂ ⊗_K W` of the matrix-model real group `G(ℝ)` (`cmHarrisRealCoefficientRep`). The
archimedean side uses the pair `(𝔤, K_∞)` of `Langlands.Shimura.Unitary.HarrisArchimedeanPair`.

## Sources

- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Mathematics Studies 151, 2001 (literature id
  `harris-taylor-2001-geometry-cohomology-simple-shimura`; PDF page = printed page + 8):
  §III.1, printed pp. 91–92: the right action of `G(𝔸^∞)` on the inverse system of the `X_U`
  (printed p. 91), and the description of `X_U(ℂ)` as the disjoint union of `#ker¹(ℚ, G)`
  copies of `G(ℚ) \ (G(𝔸^∞)/U × G(ℝ)/U_τ)`, under which this right action corresponds to right
  translation on `G(𝔸^∞)/U` (printed p. 92); §III.2, printed pp. 94–95, the lisse sheaves
  attached to a representation through the level tower.
- R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992) (literature id `kottwitz-1992-points-shimura-finite-fields`; printed page = PDF page
  + 372): §8, printed pp. 398–400. Kottwitz works at levels `K = K_p K^p` with `K_p` the
  stabilizer of a self-dual lattice at `p`, fixed. The complex points of the moduli space are a
  disjoint union, over the classes of `ker¹(ℚ, G)`, of the sets
  `G^{(i)}(ℚ) \ ((G(𝔸_f)/K) × X_∞)`. In Case A with `n` odd, an automorphism of the
  projective system in `K^p` carries each copy to the first and commutes with the action of
  `G(𝔸_f^p)` (printed p. 400). In Case A with `n` even, `ker¹(ℚ, G)` is trivial.
- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992) (literature id
  `kottwitz-1992-lambda-adic-simple-shimura`; PDF page = printed page − 652), printed p. 655.
  A representation `ξ` of `G` over a number field `L`, irreducible over the algebraic closure
  of `L`, gives a local system `ℱ` of `L`-vector spaces on `S_K(ℂ)`, and `ℱ ⊗ L_λ` comes from a
  smooth `L_λ`-sheaf on `S_K`. Kottwitz fixes an admissible representation `π_f` of `G(𝔸_f)`
  over `L`, irreducible over the algebraic closure of `L`, and considers the Hecke multiplicity
  space `W^i(π_f) = Hom_ℋ(π_f^K, H^i(S_K(ℂ), ℱ))`. For every embedding `L → ℂ`, with
  `ξ_ℂ = ξ ⊗_L ℂ` and `π_{f,ℂ} = π_f ⊗_L ℂ`, Matsushima's formula (Borel–Wallach, VII.5.2)
  gives `W^i(π_f) ⊗ ℂ = ⊕_{π_∞} m(π_{f,ℂ} ⊗ π_∞) H^i(𝔤, K_∞; π_∞ ⊗ ξ_ℂ)`, with `m(π)` the
  multiplicity of `π` in the automorphic forms transforming under the centre of `G(𝔸)` by the
  central character of `π`. This adelic form is the context of the statement
  `CMHarrisBettiMatsushimaStatement`. The argument sketched below for that statement does not
  use it. It applies Borel–Wallach's formula to each connected component, for coefficients that
  need not be irreducible.
- J. S. Milne, *Étale Cohomology*, Princeton Mathematical Series 33, 1980 (literature id
  `milne-1980-etale-cohomology`; printed page = PDF page − 14):
  - Chapter III, Theorem 3.12 with Lemma 3.15, printed pp. 117–118: Artin's comparison
    `H^i(X(ℂ), M) ≅ H^i(X_et, M)` for a smooth scheme `X` of finite type over `ℂ` and a finite
    group `M`. The proof, with Lemma 3.15, treats locally constant torsion sheaves with finite
    fibres, and refers to SGA 4, XI.
  - Chapter V, §1, printed pp. 163–164: the cohomology of an `ℓ`-adic sheaf as the limit of
    the torsion cohomology groups.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*, 2nd ed., Mathematical Surveys and Monographs 67, 2000 (literature id
  `borel-wallach-2000-continuous-cohomology-2nd-ed`; PDF page = printed page + 19):
  - Theorem I.4.1 and Corollary I.4.2 (printed p. 15), Wigner's lemma in the relative Lie
    algebra form: for `(𝔤, 𝔨)`-modules `U`, `V` with infinitesimal characters `χ_U ≠ χ_V`,
    `Ext^q_{𝔤,𝔨}(U, V) = 0`; for `U` finite-dimensional with `χ_{U^*} ≠ χ_V`,
    `H^q(𝔤, 𝔨; U ⊗ V) = 0`.
  - §I.5 (printed pp. 16–17): `G` is a Lie group with finitely many connected components and
    `K` a maximal compact subgroup. The complex of a `(𝔤, K)`-module `V` is
    `C^q(𝔤, K; V) = Hom_K(Λ^q(𝔤/𝔨), V)` (I.5.1). Theorem I.5.3 (printed p. 17) is Wigner's
    lemma in this setting: if `χ_U ≠ χ_V`, then `Ext^q_{𝔤,K}(U, V) = 0`; if `U` is
    finite-dimensional and `χ_{U^*} ≠ χ_V`, then `H^q(𝔤, K; U ⊗ V) = 0`.
  - Chapter VII (printed p. 137): `Γ` is a discrete subgroup of a Lie group `G` with finitely
    many connected components, and `K` is a maximal compact subgroup of `G`. Theorem VII.5.2
    (printed p. 148), Matsushima's formula: for `Γ` cocompact and a finite-dimensional
    `G`-module `E`, `H^*(Γ; E) = ⊕_π m(π, Γ) H^*(𝔤, K; H_π^∞ ⊗ E)`. The sum runs over the
    irreducible unitary representations `π` of `G`, and `m(π, Γ)` is the finite multiplicity of
    `π` in `L²(Γ \ G)` (VII.5.1).
- D. A. Vogan and G. J. Zuckerman, *Unitary representations with non-zero cohomology*,
  Compositio Math. 53 (1984) (literature id `vogan-zuckerman-1984-unitary-nonzero-cohomology`):
  Proposition 5.4, printed p. 74. Let `G` be a connected real semisimple Lie group with finite
  centre (§1, printed p. 51), `π` an irreducible unitary representation of `G` and `F` a
  finite-dimensional irreducible representation. Then `H^*(𝔤, K; H_K ⊗ F) = 0` unless the
  Casimir operator acts by the same scalar on `H_K` and on `F`, and if it does,
  `H^*(𝔤, K; H_K ⊗ F) = Hom_K(Λ^* 𝔭, H_K ⊗ F)`: the differential of this complex vanishes.
  In the proof of Theorem 4.1 (printed p. 72), Vogan and Zuckerman cite Wigner's lemma as
  Borel–Wallach, Theorem I.4.1.

## The level functor `cmHarrisInverseOppositeLevel`

The small levels `SmallCMLevel D` are compact open subgroups of the opposite group
`G(𝔸_f)ᵐᵒᵖ`. An arrow `V ⟶ V'` has an element `b ∈ G(𝔸_f)ᵐᵒᵖ` with `b⁻¹ k b ∈ V'` for every
`k ∈ V`. The tower `C.tower` of `HarrisLevels` is indexed by the compact open levels of `G(𝔸_f)`.
There, an arrow with element `a` (`a⁻¹ k a ∈ L` for `k ∈ K`) acts by the right translation
`[x, g] ↦ [x, g a]` (`LevelSpace.translate`).

The functor `cmHarrisInverseOppositeLevel : SmallCMLevel D ⥤ CompactOpenLevel G(𝔸_f)` sends `V`
to `CompactOpenLevel.inverseOpposite V.obj = {g | (g⁻¹)ᵒᵖ ∈ V}`, the level underlying
`cmHarrisComplexPoints`. It sends an arrow with element `b` to the arrow with element
`(bᵘⁿᵒᵖ)⁻¹`. The arrow condition holds because for `g` in the first level, the inverse of
`bᵘⁿᵒᵖ g (bᵘⁿᵒᵖ)⁻¹`, read in the opposite group, is `b⁻¹ (g⁻¹)ᵒᵖ b ∈ V'`. The Lean proof checks
this and the functor laws.

On complex points the arrow with element `b = cᵒᵖ` therefore acts by `[x, g] ↦ [x, g c⁻¹]`. A
level structure `η` corresponds to an element of `G(𝔸_f)` modulo the level (Kottwitz, JAMS,
printed p. 399). Changing `η` to `η c⁻¹` corresponds to this translation.

## The complex points of the geometric levels

For an embedding `φ : F̄ → ℂ`, with `F̄ = AlgebraicClosure F` and `ℂ` an `F̄`-algebra through `φ`:

- `cmHarrisSchemeComplexPoints φ V` is the Library's `RingPoint F̄ X̄_V ℂ`: the morphisms
  `Spec ℂ → X̄_V` over `F̄`, where `X̄_V` is the geometric level `X_V ×_F F̄`
  (`cmGeometricOverTower`). These are the complex points of `X_V ×_{F, φ|_F} ℂ`.
- `cmHarrisSchemeComplexTopology φ V` is the Library's `schemePointTopology`, coinduced from the
  complex points of the affine open subschemes.
- `cmHarrisSchemeComplexMap φ f` is composition with the level map of `f`, `p ↦ p ≫ X̄(f)`.

## `CMHarrisComplexUniformization` and `CMHarrisComplexUniformizationStatement`

A complex uniformization is a structure with these fields:

- `embedding : F̄ →+* ℂ` and `embedding_comp`: on `F`, the embedding is
  `harrisCMSection E (algebraMap L F) τ₀ C.distinguished`, the embedding of the CM field in the
  CM type above the distinguished real place;
- `index : Type` with `finite_index` and `nonempty_index`: a finite nonempty set `I`,
  classically `ker¹(ℚ, G)`;
- `homeomorph V : X_V(ℂ) ≃ₜ I × Sh_V(ℂ)` for every small level `V`. Here `X_V(ℂ)` carries
  `cmHarrisSchemeComplexTopology`, `I` the discrete topology, and `Sh_V(ℂ)` the quotient
  topology of `cmHarrisComplexPoints`;
- `homeomorph_map`: for every arrow `f : V ⟶ V'`, the level map on `X_V(ℂ)` corresponds to the
  identity on `I` times the map `C.tower.map (cmHarrisInverseOppositeLevel.map f)`.

`CMHarrisComplexUniformizationStatement` says that a complex uniformization exists.

Harris–Taylor (§III.1, printed pp. 91–92) give this description of the complex points of the
moduli space at the embedding of the reflex field: `X_U(ℂ)` is the disjoint union of
`#ker¹(ℚ, G)` copies of `G(ℚ) \ (G(𝔸^∞)/U × G(ℝ)/U_τ)`, and under this identification the
right action of `G(𝔸^∞)` on the inverse system of the `X_U` (printed p. 91) corresponds to right
translation on `G(𝔸^∞)/U` (printed p. 92). The level maps of the tower are given by this right
action, so they act by the identity on the index set, which does not depend on the level; this
is the compatibility `homeomorph_map`. Harris–Taylor refer to Kottwitz (JAMS, §8, printed
p. 400) for the description. Kottwitz works at the levels `K = K_p K^p` with `K_p` the
stabilizer of a self-dual lattice at `p`, fixed. The groups of Harris–Taylor are of his Case A,
where `ker¹(ℚ, G)` is trivial for `n` even and comes from `ker¹(ℚ, Z)`, `Z` the centre, for `n`
odd. For `n` odd, an automorphism of the projective system in `K^p` carries each copy to the
first and commutes with the action of `G(𝔸_f^p)` (printed p. 400). Kottwitz's
`G(ℚ) \ ((G(𝔸_f)/K) × X_∞)` is `Sh_K(ℂ)`. The space `X_∞` is the `G(ℝ)`-conjugacy class of
`h`. The Library's `C.Domain` is the corresponding homogeneous space of the matrix-model group
`G(ℝ)`, with `G(ℚ)` acting through the charts.

The structure fixes the embedding on `F`. For the complex conjugate embedding, composing points
with complex conjugation identifies the two point sets homeomorphically and compatibly with the
level maps.

## `CMHarrisLambdaBettiComparisonStatement`

The statement is: for every complex uniformization `u`, if `A` is a division algebra, then for
every prime `ℓ`, the derived-category instances of `CMHarrisLambdaCohomologyMatsushimaStatement`,
every place `λ` of `K` above `ℓ` and every degree `i`, there is a `K_λ`-linear isomorphism
`H^i(S_U ×_F F̄, W)_λ ≃ K_λ ⊗_K (u.index → H^i(Sh_U(ℂ), 𝒲))`.

The `λ`-adic cohomology is `K_λ ⊗_R lim_r H^i(X̄_U, ℒ_r)` (`cmHarrisLambdaCohomology_V`). Here
`R = ∏_{λ' | ℓ} 𝒪_{K,λ'}` (`HarrisCoefficientIntegers`) is the ring of `ℓ`-adic integers of `K`,
and `B = ∏_{λ' | ℓ} K_{λ'}` (`HarrisCoefficientFields`) is `R[1/ℓ] ≅ K ⊗_ℚ ℚ_ℓ`
(`harrisCoefficientRingEquiv`). The Library's stable lattice `ℒ` (`harrisLattice`) is an
`R`-lattice in the `B`-module `B ⊗_K W`, the product of lattices in the `K_{λ'} ⊗_K W`. It is
stable under the level, which acts on `B ⊗_K W` through `ρ` at the places above `ℓ`. `ℒ_r` is
the torsion sheaf defined by `ℒ/ℓ^r ℒ` through the level tower (Harris–Taylor §III.2). The
comparison is classical. The module does not prove it in Lean; the steps are the following.

1. `X_U` is smooth, and proper when `A` is a division algebra. For the torsion sheaves `ℒ_r`,
   étale cohomology does not change under the extension `F̄ → ℂ` given by `u.embedding`.
2. Artin's comparison theorem (Milne, III.3.12 and Lemma 3.15) identifies
   `H^i(X̄_U ×_{F̄} ℂ, ℒ_r)` with the cohomology of `X_U(ℂ)` with coefficients in the
   associated locally constant sheaf.
3. The sheaf `ℒ_r` is defined by the étale covers of the level tower and the action of the
   level groups. Under the homeomorphisms of `u` and their compatibility with the level maps,
   its associated sheaf is, on each copy `{j} × Sh_U(ℂ)`, the local system defined by the
   covers `Sh_{U'}(ℂ) → Sh_U(ℂ)` and the action of the level on `ℒ/ℓ^r ℒ`. The convention is
   that of `ρ` itself, not of its dual. A section `s` of the `ℓ`-adic local system satisfies
   `s(y k) = ρ(k_ℓ)⁻¹ s(y)` in `B ⊗_K W` for the level group acting through its
   `ℓ`-component. A section `f` of `𝒲 ⊗_K B`, with `f(γ x, γ g k) = ρ(γ) f(x, g)`, gives such
   a section `s(x, g) = ρ(g_ℓ)⁻¹ f(x, g)`. Here `g_ℓ` acts on `B ⊗_K W` through `ρ` at the
   places above `ℓ`, and a rational `γ` acts as its `ℓ`-component does. Under this transport
   the lattice `ℒ` becomes the subsheaf `𝒲_ℒ` of `R`-modules of `𝒲 ⊗_K B` of sections with
   `f(x, g) ∈ ρ(g_ℓ) ℒ`. On the part of `Sh_U(ℂ)` represented by `g`, the lattice in the
   Betti frame is `ρ(g_ℓ) ℒ`. The condition is well defined: `ρ(g_ℓ k_ℓ) ℒ = ρ(g_ℓ) ℒ` for `k` in the level, and for rational `γ` one has
   `ρ(γ) ρ(g_ℓ) ℒ = ρ((γ g)_ℓ) ℒ`. So the associated sheaf of `ℒ_r` on each copy is
   `𝒲_ℒ / ℓ^r 𝒲_ℒ`. This is the local system of Kottwitz's p. 655 with an integral structure,
   reduced modulo `ℓ^r`.
4. `Sh_U(ℂ)` is a compact manifold, a finite disjoint union of compact quotients of the
   symmetric space `X^+` by torsion-free discrete groups (steps 1 and 2 of the next section),
   so it has a finite triangulation. The cohomology of
   `𝒲_ℒ / ℓ^r` is that of the finite complex `C^•(𝒲_ℒ) ⊗ ℤ/ℓ^r` of cellular cochains, a
   complex of finite `R`-modules. The inverse systems of these finite modules satisfy the
   Mittag–Leffler condition, so `lim_r H^i(Sh_U(ℂ), 𝒲_ℒ / ℓ^r) = H^i(C^•(𝒲_ℒ))`, since
   `C^•(𝒲_ℒ)` consists of finitely generated free `R`-modules (Milne, V.1, for the
   definition of the limit). Let `C^•(𝒲)` be the cellular cochain complex of `𝒲`, a complex of
   finite-dimensional `K`-vector spaces. In each degree `C^•(𝒲_ℒ)` is an `R`-lattice in
   `C^•(𝒲) ⊗_K B`, so `B ⊗_R C^•(𝒲_ℒ) = C^•(𝒲) ⊗_K B`. The field `K_λ` is the factor of `B`
   at `λ`, so `R → K_λ` factors through `B`, and `K_λ` is flat over `R`. Extension of scalars
   along `R → K_λ` therefore gives
   `K_λ ⊗_R H^i(C^•(𝒲_ℒ)) = H^i(C^•(𝒲) ⊗_K K_λ) = K_λ ⊗_K H^i(Sh_U(ℂ), 𝒲)`. The cohomology
   of `I × Sh_U(ℂ)` is `I → H^i(Sh_U(ℂ), ·)` for finite `I`, which gives
   `K_λ ⊗_K (I → H^i(Sh_U(ℂ), 𝒲))`.

The statement asks for an isomorphism of `K_λ`-vector spaces only; Galois and Hecke actions
are not part of it.

## `CMHarrisBettiMatsushimaStatement`

The statement is: if `W` is finite-dimensional over `K` (`Module.Finite K W`, a hypothesis of
the proposition) and `A` is a division algebra, then for every embedding `K → ℂ` (an
`Algebra K ℂ` instance) and every `i`, a nontrivial `H^i(Sh_U(ℂ), 𝒲)` gives the following
data:

- a complex vector space `V` with a representation `π_K` of `K_∞ = harrisKInfinity` and a Lie
  algebra representation `π` of `𝔤 = HarrisLieAlgebra n (E →+* ℝ)`;
- a Lie algebra representation `σ` of `𝔤` on `ℂ ⊗_K W`.

These data satisfy:

- `(harrisPair …).IsGKModule π_K π`, `IsIrreducibleGKModule π_K π`, `IsAdmissibleGKModule π_K`;
- `IsHarrisEssentiallyUnitarizable π_K π`: unitarizable after a twist by a real power of the
  absolute value of the similitude factor;
- `IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) σ`: `σ` is the differential of the
  representation of `G(ℝ)` on `W_ℂ = ℂ ⊗_K W`;
- `harrisTensorCohomology π_K π (cmHarrisRealCoefficientRep D C ρ) σ i` is nontrivial: this is
  `H^i(𝔤, K_∞; V ⊗ W_ℂ)`.

The statement is the nonvanishing consequence of Matsushima's formula. The module does not prove
it in Lean. The argument below applies Borel–Wallach's formula (VII.5.2) on each connected
component of `Sh_U(ℂ)` after removing the split central direction of `G(ℝ)`. It then restores
that direction. It works for every `ρ` and does not use irreducibility of `W`.

Notation. `G(ℝ)` is the matrix-model group with multiplier `ν`. Let
`G(ℝ)^+ = {g | ν(g) > 0}`. Let `G^1 = {g | ν(g) = 1}`, the product over the real places of the
unitary groups of the Hermitian matrices `J_τ`. It is a connected reductive group. Let `A` be
the group of scalars `(r · 1, r²)` with `r > 0`. Then `G(ℝ)^+ = A × G^1`. The elements of
`K_∞` have positive multiplier: they preserve the eigenspaces of `J_d`, and the form is definite
on each of them. So `K_∞ = A × K_c`, where `K_c = K_∞ ∩ G^1` is the product of
`U(n − 1) × U(1)` at `d` and `U(n)` at the other real places. `K_c` is a maximal compact
subgroup of `G^1` and of `G(ℝ)^+`. The complexified Lie algebras decompose as `𝔤 = 𝔞 ⊕ 𝔤^1`
and `𝔨 = 𝔞 ⊕ 𝔨_c`. Here `𝔞` is central and spanned by `(2, 1)`, the tangent vector of
`r ↦ (r · 1, r²)` at `r = 1`.

1. Components. `Sh_U(ℂ) = G(ℚ) \ (X × G(𝔸_f)) / U` with `X = G(ℝ)/K_∞` (`C.Domain`). Put
   `X^+ = G(ℝ)^+/K_∞ = G^1/K_c`. It is connected. It is contractible, by Cartan's theorem on
   maximal compact subgroups of connected Lie groups. `X` is either `X^+` or `X^+ ⊔ s X^+` for
   an `s ∈ G(ℝ)` with `ν(s) < 0`. Take `t ∈ {1, s}` and `g ∈ G(𝔸_f)`. The image of
   `t X^+ × {g}` in `Sh_U(ℂ)` is open and connected. It is `Γ \ t X^+` with
   `Γ = {γ ∈ G(ℚ) | ν(γ) > 0, γ g U = g U}`, since an element of `G(ℚ)` maps `t X^+` into
   itself exactly when its multiplier is positive. These images are the connected components
   of `Sh_U(ℂ)`. When `A` is a division algebra, `Sh_U(ℂ)` is compact, so there are finitely
   many.
2. Each component is a compact quotient of `X^+` by a torsion-free cocompact subgroup of
   `G^1`. For `γ ∈ Γ`, `ν(γ)` is a positive rational number in `ν(g U g⁻¹) = ν(U)`. That set
   is a compact subgroup of `𝔸_f^×`, hence contained in `∏_p ℤ_p^×`, so `ν(γ)` is a unit at
   every prime. Hence `ν(γ) = 1` and `Γ ⊆ G^1`. Put `Δ = t⁻¹ Γ t`. It lies in `G^1` because
   `G^1` is normal in `G(ℝ)`, and `y ↦ t y` identifies `Δ \ X^+` with `Γ \ t X^+`. `Δ` is
   torsion-free. `U` is sufficiently small (`LevelSufficientlySmall`): at some prime `v`, every
   element of finite order of `U` has trivial component at `v`. An element of finite order of
   `Γ`, conjugated into `U`, is therefore trivial at `v`, hence trivial. `Δ` is discrete, and
   `Δ \ G^1` is compact because `Δ \ G^1 / K_c = Δ \ X^+` and `K_c` are compact.
3. Coefficients. Locally, a section of `𝒲` (`cmHarrisLocalSystem`) is a function `f` with
   `f(γ x, γ g k) = ρ(γ) f(x, g)` for `γ ∈ G(ℚ)` and `k ∈ U`. Extend scalars along `K → ℂ`.
   Let `ρ_ℝ` be the representation of `G(ℝ)` on `W_ℂ` (`cmHarrisRealCoefficientRep`), which
   restricts to `ρ` on `G(ℚ)`. Then `F(y) = ρ_ℝ(t)⁻¹ f(t y, g)` on `X^+` satisfies
   `F(δ y) = ρ_ℝ(δ) F(y)` for `δ ∈ Δ`. So on the component, `𝒲 ⊗_K ℂ` is the local system of
   the `Δ`-module `W_ℂ`, restricted from `G^1`. `X^+` is contractible and `Δ` acts freely and
   properly, so the cohomology of this local system is the group cohomology `H^i(Δ; W_ℂ)`. As
   in step 4 of the comparison, `H^i(Sh_U(ℂ), 𝒲) ⊗_K ℂ = H^i(Sh_U(ℂ), 𝒲 ⊗_K ℂ)`. So a nonzero
   `H^i(Sh_U(ℂ), 𝒲)` gives a component with `H^i(Δ; W_ℂ) ≠ 0`.
4. Matsushima's formula. Apply Borel–Wallach VII.5.2 to the connected group `G^1`, its maximal
   compact subgroup `K_c`, the cocompact `Δ` and the `G^1`-module `W_ℂ`:
   `H^i(Δ; W_ℂ) = ⊕_π m(π, Δ) H^i(𝔤^1, K_c; H_π^∞ ⊗ W_ℂ)`. A nonzero left side gives an
   irreducible unitary representation `π` of `G^1` with `m(π, Δ) ≥ 1` and a nonzero term. A
   `K_c`-equivariant linear map from the finite-dimensional `Λ^i(𝔤^1/𝔨_c)` to
   `H_π^∞ ⊗ W_ℂ` takes values in the `K_c`-finite vectors. So the term is
   `H^i(𝔤^1, K_c; H ⊗ W_ℂ)`, where `H` is the space of `K_c`-finite vectors of `π`. By
   Harish-Chandra, `H` is an irreducible admissible `(𝔤^1, K_c)`-module. The inner product of
   `π` is `K_c`-invariant on `H`, and the real Lie algebra of `G^1` acts on `H` by skew
   operators.
5. The split central direction. `ρ` is algebraic, so the scalar torus `𝔾_m` of `G` acts on
   `W` through characters `r ↦ r^m`. So `W_ℂ = ⊕_m W_m`, with `(r · 1, r²) ∈ A` acting on `W_m`
   by `r^m`. Each `W_m` is `G(ℝ)`-stable, because the scalars are central. Choose `m` with
   `H^i(𝔤^1, K_c; H ⊗ W_m) ≠ 0`. Let `V = H`. Let `K_∞ = A × K_c` act on `V` by
   `(r · 1, r²) k ↦ r^{−m} π(k)`. Let `𝔤 = 𝔞 ⊕ 𝔤^1` act with `(2, 1)` acting by `−m`, the
   differential of `r ↦ r^{−m}`, and `𝔤^1` acting by the differential of `π`. Then `A` acts
   trivially on `𝔤/𝔨 = 𝔤^1/𝔨_c` and on `V ⊗ W_m`, and by `r^{m' − m}` on `V ⊗ W_{m'}`. So
   every cochain in `Hom_{K_∞}(Λ^•(𝔤/𝔨), V ⊗ W_ℂ)` takes values in `V ⊗ W_m`. This is
   Borel–Wallach's complex (I.5.1), which is the quotient model of `harrisTensorCohomology`
   for these data (`HarishChandraPair.md`). It is `Hom_{K_c}(Λ^•(𝔤^1/𝔨_c), H ⊗ W_m)`, with
   the same differential, since the action terms can be computed on representatives in
   `𝔤^1` and `𝔤^1` is closed under the bracket. Hence
   `H^i(𝔤, K_∞; V ⊗ W_ℂ) ≅ H^i(𝔤^1, K_c; H ⊗ W_m) ≠ 0`.

The module `V`, with `σ` the complexified differential of `ρ_ℝ`, satisfies the conditions of
the statement:

- The pair data `harrisPair` are geometric in the sense of `HarishChandraPair.md`
  (conditions (G1)–(G4) there), with the full genuine tangent relation. `K_∞`, the centralizer
  of `h` in the matrix group `G(ℝ)`, is a closed subgroup of a matrix group, hence a Lie group.
  The subspace topology of the matrix group (Mathlib's topologies on units, products and
  subgroups) is its Lie group topology. Its Lie algebra is the set of `(c, X) ∈ 𝔤₀` whose
  component `X_d` commutes with `J_d`. The complex span of this Lie algebra is
  `harrisKAlgebra`, so `𝔨` is the complexification of the whole Lie algebra of `K_∞` (G1). The
  set `𝔤₀ = harrisRealForm` is a real form of `𝔤` stable under `Ad` (G2). `Ad` is conjugation
  of matrices, which is continuous, extends the adjoint action and has the bracket as its
  differential (G3). `IsHarrisTangent` relates every curve that is differentiable at `0` with
  value `1` there to the derivatives at `0` of its matrix entries and multiplier, which are its
  genuine tangent vector (G4). `V` is the module of `K_∞`-finite smooth vectors of the
  representation `r^{−m} ⊗ π` of `G(ℝ)^+ = A × G^1`, so it satisfies `IsGKModule`.
- `V` is irreducible: a `(𝔤, K_∞)`-submodule of `V` is a `(𝔤^1, K_c)`-submodule of `H`.
- `V` is admissible. Let `τ` be a continuous finite-dimensional representation of `K_∞`.
  `Hom_{K_∞}(τ, V)` is contained in `Hom_{K_c}(τ|_{K_c}, H)`. That space is finite-dimensional,
  because `τ|_{K_c}` is a finite sum of irreducible representations of the compact group `K_c`
  and `H` is admissible.
- `V` is essentially unitarizable, with `t = −m` and the inner product of `π`. For
  `k = (r · 1, r²) k_c` with `k_c ∈ K_c`,
  `⟨r^{−m} π(k_c) v, r^{−m} π(k_c) w⟩ = r^{−2m} ⟨v, w⟩ = |ν(k)|^{−m} ⟨v, w⟩`. An element
  `x = (c, X)` of `𝔤₀` has real `c`, and `x = (c/2) (2, 1) + x¹` with `x¹ = (0, X − (c/2) · 1)`
  in the real Lie algebra of `G^1`. So `x` acts by `−m c/2` plus a skew operator, and
  `⟨x v, w⟩ + ⟨v, x w⟩ = −m c ⟨v, w⟩`.
- `IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) σ` holds for the complexified
  differential `σ` of the algebraic representation `ρ_ℝ`.
- `harrisTensorCohomology πK π ρ_ℝ σ i` is `H^i(𝔤, K_∞; V ⊗ W_ℂ)`, which is nonzero by step 5.

`K_∞` is the centralizer of `h`, and the `(−1)`-eigenspace `𝔭` of the Cartan involution
`Ad h(i)` is an `Ad(K_∞)`-stable complement of `𝔨`. So the quotient model of
`harrisTensorCohomology` is also the complex `Hom_{K_∞}(Λ^• 𝔭, V ⊗ W_ℂ)`, which the real
reduction below uses.

The full Hecke-equivariant form of Matsushima's formula is not stated here.

## `CMHarrisMatsushimaRealReductionStatement`

The statement has these hypotheses:

- `3 ≤ n` or a real place other than the distinguished one;
- `ρ` absolutely irreducible and of regular highest weight;
- an embedding `K → ℂ`;
- a `(𝔤, K_∞)`-module `(π_K, π)` with the five conditions of `CMHarrisBettiMatsushimaStatement`;
- a nontrivial `H^i(𝔤, K_∞; V ⊗ W_ℂ)`.

Its conclusion is the conclusion of `CMHarrisLambdaCohomologyMatsushimaStatement`: an
irreducible admissible unitarizable `(𝔰𝔩_n(ℂ), S(U(n - 1) × U(1)))`-module `X` and an
irreducible representation `F` of `𝔰𝔩_n(ℂ)` of regular highest weight with
`H^i(𝔰𝔩_n(ℂ), 𝔨; X ⊗ F) ≠ 0`.

This is the archimedean part of the route on the page of
`CMHarrisLambdaCohomologyMatsushimaStatement`. The module does not prove it in Lean; the
argument is the following.

1. `W_ℂ` is irreducible. Its restriction to the derived group is the tensor product of the
   factors `F_τ` at the real places. The factor `F = F_d` at the distinguished place has
   regular highest weight. As a representation of the factor `𝔰𝔩_n(ℂ)` at `d`,
   `W_ℂ = F ⊗ M` with `𝔰𝔩_n(ℂ)` acting trivially on `M`.
2. Wigner's lemma, in the form of Borel–Wallach, Theorem I.5.3(ii) (printed p. 17). There `G`
   is a Lie group with finitely many components and `K` a maximal compact subgroup of `G`
   (§I.5, printed p. 16). If `U` is finite-dimensional and `χ_{U^*} ≠ χ_V`, then
   `H^q(𝔤, K; U ⊗ V) = 0`. The lemma is applied to the connected group
   `G(ℝ)^+ = A × G^1` of elements of positive multiplier, which contains `K_∞`, and to its
   maximal compact subgroup `K_c`. The notation is that of the previous section. `K_c` need not
   be maximal compact in `G(ℝ)`: for `n = 2` with a single real place, the swap matrix has
   multiplier `−1` and order two and normalizes `K_c`. `K_∞ = A × K_c` is not compact.
   `A` acts on `V ⊗ W_ℂ` by a character, by Schur's lemma on the irreducible admissible `V`
   and on the irreducible `W_ℂ`. It acts trivially on `𝔭`. So the complex
   `Hom_{K_∞}(Λ^• 𝔭, V ⊗ W_ℂ)` is zero unless this character is trivial. If it is trivial, the
   Lie algebra `𝔞` of `A` acts trivially, `𝔤/𝔨_c = 𝔭 ⊕ 𝔞` with `𝔞` central, and
   `H^*(𝔤, K_c; V ⊗ W_ℂ) = H^*(𝔤, K_∞; V ⊗ W_ℂ) ⊗ Λ^*(𝔞^*)`. So a nonzero
   `H^i(𝔤, K_∞; V ⊗ W_ℂ)` gives a nonzero `H^*(𝔤, K_c; W_ℂ ⊗ V)`. Wigner's lemma for
   `G(ℝ)^+` and `K_c` then gives `χ_V = χ_{W_ℂ^*}`. The centre of `U(𝔤)` acts on the
   irreducible admissible `V` by scalars, and on `V` and the contragredient `W_ℂ^∨` by the same
   character. The Casimir element `Ω_d` of the factor `𝔰𝔩_n(ℂ)` at `d` lies in this centre. It
   is fixed by the principal anti-automorphism `X ↦ −X` of `U(𝔤)`, so it acts on `W_ℂ^∨` by
   the scalar `c` by which it acts on `W_ℂ`, that is, on `F`. Hence `Ω_d` acts on `V` by `c`.
3. Write `K_d = S(U(n − 1) × U(1))` for the compact subgroup of `SU(n − 1, 1)`, the factor of
   the derived group at `d`. It lies in `K_∞`. With the Cartan decomposition `𝔤 = 𝔨 ⊕ 𝔭`, the
   space `𝔭` lies in the factor `𝔰𝔩_n(ℂ)` at `d` and is the `𝔭_d` of `SU(n − 1, 1)`. The
   twist of `V` is unitarizable, so its restriction to `(𝔰𝔩_n(ℂ), K_d)` is completely
   reducible, a finite direct sum of irreducible admissible modules `X_j` with
   multiplicity spaces (finite length by Harish-Chandra's admissibility). The twisting
   character `|ν|^t` is trivial on `SU(n − 1, 1)`, and its differential vanishes on
   `𝔰𝔩_n(ℂ)`. So each `X_j` is unitarizable and is the Harish-Chandra module of an irreducible
   unitary representation of `SU(n − 1, 1)`, and `Ω_d` acts on it by `c`.
4. Since `K_d ⊆ K_∞`, the complex `Hom_{K_∞}(Λ^• 𝔭, V ⊗ W_ℂ)`, which computes
   `harrisTensorCohomology` through the Cartan complement, is a subcomplex of
   `Hom_{K_d}(Λ^• 𝔭_d, V ⊗ W_ℂ)`, with the same differential. By 1 and 3, the latter is a
   finite direct sum of copies of the complexes `Hom_{K_d}(Λ^• 𝔭_d, X_j ⊗ F)`, as complexes.
5. Vogan–Zuckerman, Proposition 5.4(c), for `SU(n − 1, 1)` (connected semisimple with finite
   centre), the unitary representation with Harish-Chandra module `X_j`, and `F`: `Ω_d` acts by
   the same scalar `c` on `X_j` and on `F`, so the differential of
   `Hom_{K_d}(Λ^• 𝔭_d, X_j ⊗ F)` vanishes. Hence the differential of
   `Hom_{K_d}(Λ^• 𝔭_d, V ⊗ W_ℂ)` vanishes, and so does that of its subcomplex
   `Hom_{K_∞}(Λ^• 𝔭, V ⊗ W_ℂ)`.
6. So `H^i(𝔤, K_∞; V ⊗ W_ℂ) = Hom_{K_∞}(Λ^i 𝔭, V ⊗ W_ℂ)`, which is contained in a finite sum of
   copies of the spaces `Hom_{K_d}(Λ^i 𝔭_d, X_j ⊗ F)`. A nonzero class therefore gives a nonzero
   `Hom_{K_d}(Λ^i 𝔭_d, X_j ⊗ F)` for some `j`. By 5 this is
   `H^i(𝔰𝔩_n(ℂ), K_d; X_j ⊗ F)`. `K_d` is connected, so `K_d`-equivariance and
   `𝔨_d`-equivariance agree on these modules. This space is then the relative Lie algebra
   cohomology `H^i(𝔰𝔩_n(ℂ), 𝔨_d; X_j ⊗ F)` of the conclusion, with `X = X_j`.

The hypothesis `3 ≤ n` or a second real place is not used by this argument. It is part of the
statement because it is a hypothesis of `CMHarrisLambdaCohomologyMatsushimaStatement`. Under
this hypothesis every element of `G(ℝ)` has positive multiplier, so `G(ℝ) = G(ℝ)^+`: the form
at `d` has the unequal signature `(n − 1, 1)`, or the form at a second real place is
definite. The argument works with `G(ℝ)^+` throughout and does not need this.

## The reduction

- `nontrivial_of_nontrivial_baseChange_pi`: if `Kl ⊗_{K'} (I → M)` is nontrivial, so is `M`.
  If `M` were a subsingleton, so would be `I → M` and the tensor product.
- `cmHarrisLambdaCohomologyMatsushima_of_inputs` takes the four statements, for the same level
  `U`, representation `ρ` and universes `wS, wR` as the target, and proves
  `CMHarrisLambdaCohomologyMatsushimaStatement`. Given the hypotheses of the target and a
  nontrivial `H^i(S_U ×_F F̄, W)_λ`, the proof runs as follows:
  1. It takes a complex uniformization `u` and the comparison isomorphism for `u`.
  2. The comparison makes `K_λ ⊗_K (u.index → H^i(Sh_U(ℂ), 𝒲))` nontrivial, hence
     `H^i(Sh_U(ℂ), 𝒲)` nontrivial.
  3. It chooses an embedding `K → ℂ` (`IsAlgClosed.lift` over `ℚ`) and applies Matsushima's
     statement.
  4. It applies the real reduction to the resulting `(𝔤, K_∞)`-module.

## Notes

- `harrisKInfinity`, `harrisPair` and `harrisTensorCohomology` need decidable equality on the
  set `E →+* ℝ` of real places. The statements take it from `open scoped Classical`, as
  `cmHarrisRealCoefficientMap` does.
- The four statements are separate so that each can be proved on its own. The uniformization
  enters the comparison as a hypothesis, so the comparison can be proved for an arbitrary
  uniformization.
