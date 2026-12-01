# Finite étale cohomology of proper schemes with constant ℤ/p coefficients in characteristic p

The module `Langlands.Cohomology.EtaleFiniteness.ConstantCharProof` proves the proposition
`Langlands.Cohomology.ProperConstantCharEtaleFinitenessStatement` (module
`Langlands.Cohomology.EtaleFiniteness.ConstantPrimeStatement`) as the theorem

```lean
theorem Langlands.Cohomology.properConstantCharEtaleFiniteness {k : Type u} [Field k]
    [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (p : ℕ) [Fact p.Prime] [CharP k p] : ProperConstantCharEtaleFinitenessStatement f p
```

that is: if \(X\) is proper over \(\operatorname{Spec} k\), with \(k\) algebraically closed of
characteristic the prime \(p\), then every étale cohomology group
`Sheaf.H (X.constantZMod p) q`, that is \(H^q(X_{\text{ét}}, \mathbb Z/p)\), is finite. This is the
case \(F = \mathbb Z/p\), \(p = \operatorname{char} k\), of SGA 4, Exposé XIV (Artin),
Corollaire 1.2 (SGA 4 Tome 3, Lecture Notes in Mathematics 305, printed p. 145); the statement's
Markdown page `ConstantPrimeStatement.md` explains the objects and the specialization.

The proof follows the classical Artin–Schreier argument (also sketched in the remarks on proofs of
`ConstantPrimeStatement.md`), not the route of SGA 4 XIV, which deduces the corollary from the
finiteness theorem for proper direct images.

## Mathematical proof

Let \(\wp : \mathbb G_a \to \mathbb G_a\), \(\wp(x) = x^p - x\), on the small étale site of
\(X\). The sequence \(0 \to \mathbb Z/p \to \mathbb G_a \xrightarrow{\wp} \mathbb G_a \to 0\) is
exact.

1. **Coherent cohomology.** \(H^n(X_{\text{ét}}, \mathbb G_a)\) is isomorphic to the Zariski
   cohomology \(H^n(X, \mathcal O_X)\), by an isomorphism compatible with multiplication by global
   functions of \(X\). Since \(X\) is proper over \(k\), \(H^n(X, \mathcal O_X)\) is a
   finite-dimensional \(k\)-vector space, with \(k\) acting through
   \(k \to \Gamma(X, \mathcal O_X)\).
2. **Frobenius.** The Frobenius \(\varphi = \wp + 1 : x \mapsto x^p\) of \(\mathbb G_a\) satisfies
   \(\varphi(r x) = r^p \varphi(x)\) for global functions \(r\). So the map \(F\) it induces on
   \(V = H^n(X, \mathcal O_X)\) is \(p\)-semilinear over \(k\), and \(\wp\) induces \(F - 1\).
3. **Lang–Steinberg.** For a \(p\)-semilinear endomorphism \(F\) of a finite-dimensional vector
   space over an algebraically closed field, \(F - 1\) is surjective and its kernel, the fixed
   points of \(F\), is finite. So \(\wp\) is surjective on every \(H^n(X_{\text{ét}}, \mathbb G_a)\),
   with finite kernel.
4. **Long exact sequence.** In
   \(H^{q-1}(\mathbb G_a) \xrightarrow{\wp} H^{q-1}(\mathbb G_a) \xrightarrow{\delta}
   H^q(\mathbb Z/p) \to H^q(\mathbb G_a) \xrightarrow{\wp} H^q(\mathbb G_a)\)
   the connecting map \(\delta\) is zero, because \(\wp\) is surjective on \(H^{q-1}\) (for
   \(q = 0\) injectivity of \(H^0(\mathbb Z/p) \to H^0(\mathbb G_a)\) holds because
   \(\mathbb Z/p \to \mathbb G_a\) is a monomorphism). So \(H^q(\mathbb Z/p)\) injects into the
   kernel of \(\wp\) on \(H^q(\mathbb G_a)\), which is finite.

## The Lean proof

The file sets `backward.isDefEq.respectTransparency false` and
`backward.isDefEq.respectTransparency.types false`, as the weil-conjectures modules it uses do.
With the default settings, instance search does not find the group structure on
`Scheme.Modules.H (SheafOfModules.unit X.ringCatSheaf) n`, the type that appears in the
comparison theorem of step 1.

- `finite_sheafH_X₁_of_shortExact` (any site, any short exact sequence
  `S : ShortComplex (Sheaf J AddCommGrpCat)`): if `Sheaf.H.map S.g n` is surjective for
  `n + 1 = q` and `{x : Sheaf.H S.X₂ q // Sheaf.H.map S.g q x = 0}` is finite, then
  `Sheaf.H S.X₁ q` is finite. Injectivity of `Sheaf.H.map S.f q` comes, for `q = 0`, from
  `Sheaf.H.addEquiv₀_map` and the monomorphism `S.f`. For `q = n + 1` it comes from the
  exactness lemmas `Sheaf.H.exact_δSucc_map` and `Sheaf.H.exact_map_δSucc` of the weil-conjectures
  package: an element killed by `S.f` is `δ y`, and `y` is in the image of `S.g`, so `δ y = 0`.
  The image of `Sheaf.H.map S.f q` lies in the kernel of `Sheaf.H.map S.g q` by
  `Sheaf.H.exact_map_map`.
- `gaFrobenius X p hp := X.gaArtinSchreier p hp + 𝟙 X.gaSheaf` (an `abbrev`), with
  `gaFrobenius_app_apply`: on sections it is \(x \mapsto x^p\)
  (`Scheme.gaArtinSchreier_app_apply` and `sub_add_cancel`).
- `etaleAdditiveSmul_comp_gaFrobenius`:
  `etaleAdditiveSmul X r ≫ gaFrobenius X p hp = gaFrobenius X p hp ≫ etaleAdditiveSmul X (r ^ p)`,
  checked on sections as \((x r)^p = x^p r^p\). Here `Scheme.Modules.etaleAdditiveSmul X r` is
  the weil-conjectures endomorphism "multiplication by the global function `r`" of
  `X.etaleAdditiveSheaf`. The sheaves `X.etaleAdditiveSheaf` and `X.gaSheaf` have, by definition,
  the same underlying presheaf (the étale structure presheaf followed by the forgetful functors
  to additive groups and the universe lift), so the two sides compose definitionally.
- `surjective_and_finite_ker_sheafH_gaArtinSchreier` (steps 1–3). `X` is quasi-compact and
  separated because `f` is proper and `Spec k` is affine. Then
  `Scheme.Modules.exists_canonical_additive_cohomology_square (𝟙 X) n` gives an additive
  isomorphism `e : Sheaf.H X.etaleAdditiveSheaf n ≃+ Scheme.Modules.H 𝒪_X n` with
  `e (H.map (etaleAdditiveSmul X r) x) = H.map (smulHom 𝒪_X r) (e x)`. With the
  `k`-module structure `Scheme.Modules.moduleHOfSpec f 𝒪_X n` (restriction of scalars along
  `ρ : k ≅ Γ(Spec k, ⊤) ⟶ Γ(X, ⊤)`), `Scheme.Modules.hasFiniteH_of_isProper f 𝒪_X n` gives
  `Module.Finite k`. The unit module `𝒪_X` is quasi-coherent (`isQuasicoherent_unit`) and of
  finite presentation (as an invertible, hence finite locally free, module). Hence
  `c • y = e (H.map (etaleAdditiveSmul X (ρ c)) (e.symm y))`, and the map
  `F y = e (H.map (gaFrobenius X p hp) n (e.symm y))` is a `frobenius k p`-semilinear map,
  by `etaleAdditiveSmul_comp_gaFrobenius`. By `Sheaf.H.map_add_apply` and
  `Sheaf.H.map_id_apply`, `F (e x) - e x = e (H.map (gaArtinSchreier p hp) n x)`. Surjectivity
  then follows from `LinearMap.Frobenius.surjective_sub_id F`. Finiteness of the kernel follows
  from `LinearMap.Frobenius.finite_fixedPoints F`, because `x ↦ e x` maps the kernel injectively
  into the fixed points of `F`.
- `properConstantCharEtaleFiniteness` (step 4). `hp : (p : Γ(X, ⊤)) = 0` comes from
  `CharP k p` through `ρ`. `Scheme.artinSchreierSequence_shortExact` is the short exact sequence
  `kernel ℘ → 𝔾ₐ → 𝔾ₐ`, so `finite_sheafH_X₁_of_shortExact` and the previous theorem make
  `Sheaf.H (kernel ℘) q` finite. `Scheme.constantZModIsoKernelGaArtinSchreier` identifies
  `X.constantZMod p` with `kernel ℘`. `Sheaf.H.map` of this isomorphism is injective on
  `Sheaf.H (X.constantZMod p) q` (its inverse gives a left inverse), so this group is finite.

The axioms of `properConstantCharEtaleFiniteness` are `propext`, `Classical.choice` and
`Quot.sound`.

## Dependencies

- Mathlib: sheaf cohomology `CategoryTheory.Sheaf.H` and its functoriality.
- The weil-conjectures package (commit `a25955cde4f85f67bef3149a6efc3efe20c22132`):
  - `WeilConjectures.AlgebraicGeometry.Sites.ArtinSchreier`: `gaArtinSchreier`,
    `artinSchreierSequence_shortExact` and `constantZModIsoKernelGaArtinSchreier`;
  - `WeilConjectures.AlgebraicGeometry.Curve.CanonicalAdditiveCohomologyComparison`:
    `exists_canonical_additive_cohomology_square` and `etaleAdditiveSmul`;
  - `WeilConjectures.AlgebraicGeometry.Cohomology.ProperFinite`: `hasFiniteH_of_isProper`;
  - `WeilConjectures.LinearAlgebra.SemilinearFrobenius`: `LinearMap.Frobenius.surjective_sub_id`
    and `LinearMap.Frobenius.finite_fixedPoints`;
  - `WeilConjectures.Mathlib.CategoryTheory.Sites.SheafCohomology.Basic`: the long exact
    cohomology sequence (`Sheaf.H.δSucc`, `Sheaf.H.exact_map_map`, `Sheaf.H.exact_map_δSucc`,
    `Sheaf.H.exact_δSucc_map`);
  - `WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree`: invertible and finite
    locally free sheaves of modules.
- The Library statement module `Langlands.Cohomology.EtaleFiniteness.ConstantPrimeStatement`.
