# Frobenius forms from Frobenius-compatible geometric isomorphisms

This module builds a Frobenius form `GeometricGrading.Form Γ` (defined in
`Langlands.Endoscopy.Weighted.FacetFrobeniusDescent`) from less data. It needs
an affine group `G` over the finite field `k` and an isomorphism
`ψ : G_kbar ≅ (Γ.S.G)_kbar` of base changes to `kbar = AlgebraicClosure k`
that satisfies the `frobenius` clause of `Form` on `kbar`-points:

```
GeometricGrading.Form.ofFrobenius (Γ) (G) [IsAffineHom G.X.hom]
  (ψ : G_kbar ≅ (Γ.S.G)_kbar) (hψ : Γ.FrobeniusCompatible ψ) : Γ.Form
```

`GeometricGrading.FrobeniusCompatible Γ ψ` is the `frobenius` field of `Form`
word for word: `ψ ∘ Frob_G = Γ.twistPoints ∘ Frob ∘ ψ` on `kbar`-points, where
`Frob = arithmeticFrobenius k`. This file does not prove
`FrobeniusFormStatement`. It reduces it to the existence of a pair `(G, ψ)` with
`FrobeniusCompatible`. The other clauses of `Form` are derived as follows.

- `reductive`: `isConnectedReductive_of_frobeniusIso`. `Γ.S.G` is connected
  reductive, hence so is its base change to `kbar`
  (`IsConnectedReductive.baseChange_of_algebraicExtension`). Then `G_kbar` is
  connected reductive (`IsConnectedReductive.of_iso ψ`), and so is `G`
  (`IsConnectedReductive.of_fieldExtension`).
- `rank`: `splitRank_eq_of_iso ψ` gives equal split ranks, and `Γ.rank` gives
  the bound.
- `lie`: `twistLie_eq_self_iff`. This is Galois descent for Lie algebras along
  `k → kbar`, explained below.

Throughout, `kbc` is `Lie.kernelBaseChangeLinearEquiv k K _ K`, which
identifies the Lie algebra (identity kernel over the dual numbers) of a base
change `M_K` with the `K`-points of the Lie algebra of `M`.

## Fixed vectors of the Frobenius

- `mem_range_of_arithmeticFrobenius_eq`: an element `z` of `kbar` fixed by
  `Frob` lies in `k`. With `q = |k|`, the elements of `k` are `q` distinct roots
  of `X^q - X`, a polynomial of degree `q` over `kbar`. So they are all its
  roots, and `z` is one of them.
- `exists_lieKernelMapLinear_eq_of_frobenius_smul`: for `G` locally of finite
  type, a vector `X ∈ Lie(G)(kbar)` with `Frob • X = X` is the extension of
  scalars of a rational vector `X₀ ∈ Lie(G)(k)`. The proof uses the finite
  coordinates `Lie.finiteCoordinates G`, which are natural in the coefficient
  algebra. The coordinates of `X` are therefore fixed by `Frob`, and so they
  lie in `k`. `X₀` is the rational vector with these coordinates.

## Differentials of homomorphisms of base changes

The section `Ring` works over commutative rings `k → K`. For a homomorphism
`f : G_K ⟶ H_K`, `baseChangeLie f` is its differential
`Lie.targetMapLinear f K`, read through `kbc` as a map
`Lie(G)(K) → Lie(H)(K)`.

- `baseChangeLie_inv_hom`, `baseChangeLie_hom_inv`: the differentials of `ψ`
  and `ψ⁻¹` are inverse to each other (`Lie.targetMapLinear_comp`,
  `Lie.targetMapLinear_id`).
- `constantHom c` is the constant morphism `G_K → H_K` with value a point
  `c ∈ H_K(K)`. By `comp_constantHom`, each test point composed with it is
  `c`; this rests on `hom_ext_algSpec_self`, since `Spec K` over itself is
  terminal.
- `baseChangeLie_eq_of_hom_eq`: suppose that, as a morphism of schemes,
  `ψ = (c · φ · c⁻¹) ≫ α`. Then `d ψ = d α ∘ Ad(c) ∘ d φ`. The two sides agree
  on each Lie vector `W` (a dual-number point) by `MonObj.comp_mul` and
  `GrpObj.comp_inv`. Here `Ad(c) W` is `c · W · c⁻¹`, and
  `adjoint_baseChange_symm` (from `Lie.kernelBaseChangeLinearEquiv_adjoint`)
  carries it through `kbc`.
- `baseChangeLie_descentConjugate`: for `σ ∈ Aut_k(K)`, the differential of
  the conjugate `descentConjugate … σ f` of `f` by `Spec σ` satisfies
  `d(σf)(σ • Z) = σ • d f (Z)`. The Galois action on `Lie(M)(K)` is the
  coefficient action `lieKernelMapLinear M σ`. This is the Library lemma
  `targetMapLinear_descentConjugate_baseChangeGaloisEquiv`, transported
  through `kbc` with `Lie.baseChangeGaloisEquiv_apply`. The proof is split into
  three steps (`baseChangeLie_descentConjugate_aux₁`, `_aux₀`, `_aux₂`).
  The Library lemma takes its coefficients as `CommRingCat.of K`, while
  `baseChangeLie` takes them as `K`. The two differentials are definitionally
  equal (`targetMapLinear_coefficient_eq`,
  `kernelBaseChange_targetMapLinear_coefficient_eq`, both `rfl` for a free
  vector). Step `_aux₀` uses this lemma at the vector it needs; checking the
  definitional equality there directly is too slow for the kernel.

## Points

`geometricPointMap f z` is the action of `f : G_K ⟶ H_K` on `K`-points of `G`,
read through `Lie.affineBaseChangeEquiv`. Over fields `k → K`,
`geometricPointMap_descentConjugate` gives `(σf)(σ • z) = σ • f(z)`. Its proof
goes through the Galois test points `Lie.galoisTestPoint`, using
`galoisTestPoint_comp_of_descentPoint`, `galoisTestPoint_injective` and
`descentPoint_comp_descentConjugate`.

`hom_eq_of_geometricPointMap`: let `K` be algebraically closed and `H` smooth
and locally of finite type over `k`. If `ψ` agrees on `K`-points with
`z ↦ α(c · φ(z) · c⁻¹)`, then `ψ = (c · φ · c⁻¹) ≫ α` as morphisms of schemes.
`H_K` is smooth over the field `K`, hence reduced
(`Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field`).
So morphisms out of `H_K` are determined by their `K`-points
(`hom_ext_rationalPoints`). The proof compares the two sides after
precomposing with `ψ⁻¹ : H_K → G_K`, then cancels this isomorphism. Smoothness
is needed only for `H`, not for `G`.

`baseChangeLie_galois` combines the three results. If `ψ` is, on points, the
`α`-twisted `c`-conjugate of its own conjugate by `Spec σ`, then
`d ψ(σ • Z) = d α(Ad(c)(σ • d ψ(Z)))`.

## The Frobenius form

In the section `Form`, `K = kbar` and `σ = Frob`.

- `geometricPointMap_eq_twist` restates `FrobeniusCompatible` in the shape
  `baseChangeLie_galois` asks for. Write `ϑ` for
  `Γ.S.p.toSplitPinning.basedRootDatumAutLift Γ.twist` and `g` for `Γ.conj`.
  On points, `ψ` is the `ϑ`-twisted `g`-conjugate of its conjugate by
  `Spec Frob`. The proof substitutes `z = Frob • z'` and uses
  `geometricPointMap_descentConjugate`.
- `twistLie_eq_baseChangeLie` (`rfl`): `Γ.twistLie Y = d ϑ(Ad(g)(Frob • Y))`.
- `baseChangeLie_frobenius`: `d ψ(Frob • Z) = Γ.twistLie (d ψ(Z))`.
- `formLie_eq_baseChangeLie`: `formLie ψ X = kbc⁻¹ (d ψ(X ⊗ 1))`.
- `twistLie_eq_self_iff`, the `lie` clause. If `Γ.twistLie Y = Y`, then
  `baseChangeLie_frobenius` and the inverse differential show that
  `d ψ⁻¹(Y)` is fixed by `Frob`. It is then `X₀ ⊗ 1` for a rational `X₀`
  (`exists_lieKernelMapLinear_eq_of_frobenius_smul`). Conversely, `X ⊗ 1` is
  fixed by `Frob` (`Lie.lieKernelMapLinear_base_fixed`), so its image under
  `d ψ` is fixed by `Γ.twistLie`.

`G` is smooth because it is connected reductive. `Form.ofFrobenius` uses this
when it applies `twistLie_eq_self_iff`, which needs `G` locally of finite type.

The descent pattern is that of Waldspurger, *Endoscopie et changement de
caractéristique*, §2.6: a form over `k` of the split group is described by the
twisted Frobenius on the geometric group, and its rational Lie algebra is the
fixed space of the twisted Frobenius on the geometric Lie algebra.
