# Conjugations of a pinned dual group that preserve its splitting (statement)

Module `Langlands.Endoscopy.Cover.PinnedDualGroupConjugation`, namespace
`Langlands.Endoscopy.Cover`. It imports `Langlands.Endoscopy.Cover.PinnedDualGroup` and contains
one Prop-valued definition, `PinnedDualGroup.PinnedConjugationStatement`. It does not prove it.

## The statement

Fix a split root pairing `P : SplitPairing F K T I` with base `b`, a group `W` with a topology, a
continuous homomorphism `q : W →ₜ* (K ≃ₐ[F] K)`, a matrix L-group `L` over `W`, and a pinned
complex dual group `D : PinnedDualGroup P b L`. Write `j = D.torusEmbedding`, `x_i =
D.rootEmbedding i` and `ρ(σ) = torusAction F K T σ` for the Galois action on
`Y = X_*(T_K)`. Let `w ∈ W` and `g ∈ GL_n(ℂ)` with `(g, w) ∈ L.group`. Assume:

1. **Torus.** For some `ω ∈ P.weylGroup` and all `t ∈ T̂ = Hom(Y, ℂ^×)`:
   `g j(t) g⁻¹ = j(weylOnDual P ω⁻¹ (t ∘ ρ(q w)⁻¹))`, that is, `j` of
   `t ∘ ρ(q w)⁻¹ ∘ (ω⁻¹)^∨`, with `(ω⁻¹)^∨` the coweight map of `ω⁻¹`.
2. **Simple root homomorphisms.** For each `i ∈ b.support` there is `i' ∈ b.support` with
   `g x_i(c) g⁻¹ = x_{i'}(c)` for all `c ∈ ℂ`.

Then there is a pinned automorphism `θ : D.pinning.Iso D.pinning` of the split pinning of
`D.group` such that:

* `D.matrix (θ x) = g D.matrix(x) g⁻¹` for all complex points `x` of `D.group`;
* for some `ω ∈ P.weylGroup` and all characters `χ` of the pinned torus `T̂`,
  `D.datum.weightMap ((characterLattice.congr θ.torusIso).symm χ) =
  ρ(q w)⁻¹ ((ω⁻¹)^∨ (D.datum.weightMap χ))`.

These two clauses are the field `pinned` of `Cover.IsPinnedWeilSection` (module
`Cover.PinnedDualGroup`) at `w` for a section with `s(w) = g`. So, for a section `s` that already
satisfies the fields `mem`, `map_mul` and `locallyConstant`, the statement reduces the field
`pinned` to two conditions on matrices: the action on `j(T̂)` and the permutation of the simple
root homomorphisms.

`characterLattice.congr e χ` is `e.inv ≫ χ`, so `(characterLattice.congr θ.torusIso).symm χ` is
the character `χ ∘ θ_T`, where `θ_T` is the restriction of `θ` to `T̂`.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271, §2.6. A Γ-splitting of `Ĝ` is a splitting `(B, T, {X_α})`, i.e. a pinning of the complex
reductive group `Ĝ`, preserved by the action of the Weil group. In the L-group, `w` acts on `Ĝ`
by conjugation by an element `g` with `(g, w) ∈ ᴸG`. The statement says that this conjugation is
a pinned algebraic automorphism as soon as it preserves the torus, acting there through the
Galois action up to a Weyl element, and permutes the simple root homomorphisms of the pinning.
The statement is derived: it rephrases, in the Library's matrix model, the standard fact that an
automorphism of the abstract group `Ĝ(ℂ)` induced by conjugation in `GL_n(ℂ)` is algebraic.

## Why it holds

The argument uses only standard facts on affine algebraic groups over `ℂ`.

1. **Conjugation preserves the dual group.** `L.group` is a subgroup of `GL_n(ℂ) × W`, and
   `L.dual` is its fibre over `1`. Conjugating `(h, 1)` by `(g, w)` gives `(g h g⁻¹, 1)`. So
   conjugation by `g` maps `L.dual` onto itself.
2. **It is algebraic.** `D.rep` is a closed immersion of `D.group` into `GL_n` whose complex
   points have image `L.dual` (fields `isClosedSubgroup` and `dual_eq`). `D.group` carries a
   split pinning, so it is smooth over `ℂ`. Hence its image `Z ⊂ GL_n` is a reduced closed
   subscheme of finite type over `ℂ`, and `Z` is the Zariski closure of its complex points.
   Conjugation by `g` is an automorphism of the scheme `GL_n` that maps `Z(ℂ)` onto itself, so
   it maps `Z` onto `Z`. This gives an automorphism `θ` of the group scheme `D.group` with
   `D.matrix ∘ θ = g (·) g⁻¹` on complex points.
3. **Torus.** By hypothesis 1, `θ` maps the complex points of `T̂` onto themselves. `T̂` is a
   split torus, hence smooth, so the argument of step 2 gives the restriction `θ_T`, which is
   the field `square` of a pinned isomorphism. Injectivity of `j`
   (`PinnedDualGroup.torusEmbedding_injective`) gives
   `θ_T(torusPoint t) = torusPoint(t ∘ ρ(q w)⁻¹ ∘ (ω⁻¹)^∨)`. Evaluate a character `χ` with
   `characterValues_torusPoint`. This gives
   `t(D.datum.weightMap (χ ∘ θ_T)) = t(ρ(q w)⁻¹ ((ω⁻¹)^∨ (D.datum.weightMap χ)))` for all
   `t ∈ Hom(Y, ℂ^×)`. These homomorphisms separate the points of `Y`, because `ℂ^×` is divisible
   and contains all roots of unity. This is the character identity of the conclusion, with the
   `ω` of hypothesis 1.
4. **Roots, coroots and simple roots.** An automorphism that preserves `T̂` permutes the roots
   and the coroots of `(D.group, T̂)`. This gives `indexEquiv`, `root_eq` and `coroot_eq`. The
   simple root homomorphism `x_i` is the matrix form of the normalized root parametrization of
   the simple root `D.datum.indexEquiv.symm i` (`PinnedDualGroup.rootEmbedding_of_mem`). By
   hypothesis 2 and the density argument of step 2, `θ` maps the root group of a simple root
   onto the root group of a simple root, compatibly with the parametrizations. `T̂` acts on a
   root group through its root, so `θ` maps simple roots to simple roots. Since `indexEquiv` is
   injective and there are finitely many simple roots, it maps the set of simple roots onto
   itself (`simple_iff`).
5. **Root vectors.** The root vector `X_a` of a simple root `a` is the differential of its
   normalized parametrization. Differentiating `θ ∘ x_a = x_{a'}` at `0` gives `dθ(X_a) = X_{a'}`
   (`rootVector_eq`).

Steps 2–5 give the pinned isomorphism `θ` and its matrix form, and step 3 gives the character
identity.
