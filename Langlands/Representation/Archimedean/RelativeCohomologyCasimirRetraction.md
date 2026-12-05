# Injectivity on relative cohomology from Casimir-finite retractions

The module `Langlands.Representation.Archimedean.RelativeCohomologyCasimirRetraction` gives
algebraic criteria for a map of `(𝔤, K)`-modules `ι : A → M` to induce an injective map on
relative Lie algebra cohomology `H^q(𝔤, K; −)` of a Harish-Chandra pair `P`
(`HarishChandraPair K L`). All vector spaces are over `ℂ`. It builds on the module
`RelativeCohomologyLocalRetraction`.

## Polynomials in commuting operators

The results in this section live in the namespace `Langlands.Archimedean.GKModuleOrthogonal`.

- `commute_aeval_of_commute`: if `S` and `T` commute, then `S` commutes with every polynomial
  `p(T)`.
- `exists_monic_forall_aeval_eq_zero`: let `G` be a finite-dimensional subspace of `V` such that
  every vector of `G` is killed by some monic polynomial in `T`. Then one monic polynomial in
  `T` kills all of `G`. The proof takes the product of the polynomials of a basis of `G`.
- `exists_monic_aeval_add_smul_eq_zero`: let `S` and `T` be commuting operators, `c ∈ ℂ`, and
  `p`, `q` monic. There is a monic `r` such that `r(S + cT) v = 0` for every `v` with
  `p(S) v = 0` and `q(T) v = 0`. The polynomial `r` depends only on `S`, `T`, `c`, `p`
  and `q`, and not on `v`. Proof: `N = ker p(S) ∩ ker q(T)` is stable under `S` and `T`. The
  restrictions `S'`, `T'` to `N` commute and satisfy `p(S') = 0` and `q(T') = 0`. They generate
  a commutative subalgebra of `End(N)` (`Algebra.isMulCommutative_adjoin`), in which `S'` and
  `T'` are integral over `ℂ`. Sums and scalar multiples of integral elements of a commutative
  algebra are integral (`IsIntegral.add`, `IsIntegral.smul`). A monic `r` with
  `r(S' + cT') = 0` therefore exists, and it kills every `v ∈ N`.

## Retractions from finite joint kernels

- `translateKernel ρ Ω p` is the subspace of vectors `a` such that `p(Ω)` kills every translate
  `ρ(k) a`, `k ∈ K`: the intersection over `k` of the kernels of `p(Ω) ∘ ρ(k)`.
  `mem_translateKernel` restates membership.
- `exists_retraction_of_finite_casimirKernels`. The data are:
  - an injective coefficient intertwiner `ι : A → M` (`coefficientIntertwiners`, which commute
    with both the `K`-actions and the Lie actions), where the action of `K` on `A` is covariant
    for `P.ad`;
  - a sesquilinear form `B` on `M` with `B(v, v) = 0 ⇒ v = 0`, invariant under `K`, and such
    that for every `X` there are `Y` and `c` with `B(Xv, w) = B(v, Yw) + c B(v, w)`;
  - an operator `H_M` on `M` that is self-adjoint for `B` and locally finite: every vector is
    killed by a monic polynomial in `H_M`;
  - an operator `H_A` on `A` with `ι ∘ H_A = H_M ∘ ι`, which preserves every Lie-stable subspace
    of `A`;
  - an operator `Ω` on `A` commuting with the Lie action, such that
    `ker p(Ω) ∩ ker q(H_A)` is finite-dimensional for all monic `p`, `q`.

  Then for every monic `p` there is a coefficient intertwiner `r : M → A` with `r (ι a) = a`
  for every `a ∈ translateKernel ρA Ω p`.

  Proof: `U' = translateKernel ρA Ω p` is stable under `K` and the Lie algebra. Its
  image `U = ι(U')` is stable under `K`, the Lie algebra and `H_M`. Each `U ∩ ker q(H_M)` lies
  in `ι(ker p(Ω) ∩ ker q(H_A))`, so it is finite-dimensional. By
  `isCompl_orth_of_finite_inf_polynomialKernels`, `U` and its orthogonal `orth B U` are
  complementary. By the Library lemmas `orth_invariant` and `orth_lie_invariant`, `orth B U` is
  stable under `K` and the Lie algebra. Hence the projection onto `U` along `orth B U` commutes
  with both actions (`projection_comm`). Composed with `ι⁻¹ : U → U'`, it gives `r`.

## Injectivity on cohomology

These results live in the namespace `Langlands.Archimedean.HarishChandraPair`.

- `tensor_eq_sum_basis_right`: for a basis `b` of `W`, every `y ∈ A ⊗ W` equals
  `∑_j y_j ⊗ b_j`, where `y_j` is the image of `y` under `id ⊗ b.coord j`, followed by `A ⊗ ℂ ≅ A`.
- `cohomologyMap_injective_of_finite_retractions`. The data are:
  - coefficient intertwiners `ι : A → M`, `ι' : A → M'` and `j : M' → M`, where `j` is
    injective, `j ∘ ι' = ι`, and the range of `j` contains every `K`-finite vector of `M`;
  - a coefficient intertwiner `g : W₁ → W₂` of finite-dimensional modules with an
    intertwining left inverse `s`;
  - for every finite-dimensional subspace `G ⊆ A`, an intertwiner `r : M' → A` with
    `r (ι' a) = a` for `a ∈ G`.

  The Lie algebra `L` is finite-dimensional. Under these hypotheses `ι ⊗ g` induces an
  injective map on `H^q(𝔤, K; −)` for every `q`.

  Proof: `ι ⊗ g` factors as `(j ⊗ id) ∘ (ι' ⊗ g)`. The Library lemma
  `cohomologyMap_tensor_bijective` (module `RelativeCohomologyFiniteVectors`) says that `j ⊗ id`
  induces a bijection, since relative cochains only take `K`-finite values. For `ι' ⊗ g`, apply
  `cohomologyMap_injective_of_cocycle_retractions`. Given a cocycle `c` with values in
  `A ⊗ W₁`, expand its values in a basis of `W₁`. The coordinate cochains have
  finite-dimensional spans of values (`finite_span_range_alternatingMap`), since `L` and the
  degree are finite. Let `G` be the sum of these spans, take the retraction `r` for `G`, and use
  `r ⊗ s` as the retraction for `c`.

## Intended use and provenance

The two criteria have independent hypotheses. The finite joint kernels in
`exists_retraction_of_finite_casimirKernels` do not by themselves put the coordinates of a
cocycle into a translate kernel: for trivial `K`, a one-dimensional abelian `𝔤 = ℂX`,
`A = ℂ[x] ⊂ M = ℂ[x, x⁻¹]` with `X` acting by multiplication by `x`, `H = 0` and `Ω` equal to
multiplication by `x`, all joint kernels vanish, while the inclusion kills the nonzero class of
`1` in `H^1 = A / xA`. An application must therefore supply a monic polynomial in `Ω` that kills
the `K`-translates of the coordinates of the given cocycle.

The hypotheses model the setting of a compact quotient `Γ \ G`. There `M` is the space of smooth
`K`-finite functions, on which the Casimir operator `H_M` of `K` is locally finite, and `B` is
the `L²` pairing. The module `A` is a space of automorphic forms, on which the Casimir `Ω` of `G`
acts, and each automorphic form is `Z(𝔤)`-finite. For one relative cocycle the span of its
coordinates is finite-dimensional, and it is `K`-stable, because the cocycle is
`K`-equivariant and `K` acts on the finite-dimensional coefficient module. Since `Ω` is locally
finite on this span, one monic polynomial `p` kills the whole span
(`exists_monic_forall_aeval_eq_zero`), hence every `K`-translate of every coordinate. So the
retraction obtained from this `p` covers the cocycle, which is all that
`cohomologyMap_injective_of_cocycle_retractions` needs.

The statements are derived. Borel and Wallach, *Continuous cohomology, discrete subgroups, and
representations of reductive groups* (2nd ed., 2000), I.1.1–1.2 (printed pp. 7–8), supply the
Chevalley–Eilenberg differential and the `(𝔤, 𝔨)`-relative cochains; the Library's
`HarishChandraPair.cochains` imposes `K`-equivariance in addition, and coefficient morphisms act
on cochains by postcomposition. The use of an invariant positive form to split off a submodule
is the algebraic part of the decomposition
`H^*(Γ; E) = ⊕_π m(π, Γ) H^*(𝔤, K; H_{π,0} ⊗ E)` for cocompact `Γ` in Borel and Wallach
VII.5.1–5.2 (printed pp. 147–148), where `H_{π,0}` is the space of smooth `K`-finite vectors of
`π`. The module proves no such decomposition. It proves only the criteria above, by projecting
onto one algebraic image subspace under the finite-kernel assumptions, and it does not use `L²`
theory.
