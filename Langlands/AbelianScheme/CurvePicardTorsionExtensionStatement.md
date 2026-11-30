# Rational points and full torsion of the Picard group after a finite separable extension

`Langlands.AbelianScheme.CurvePicardTorsionExtensionStatement` states that a
smooth proper geometrically connected curve over a field acquires a rational
point and the full `n`-torsion `(ℤ/nℤ)^{2g}` in its Picard group over a finite
separable extension of the base field, for every `n` prime to the
characteristic. The module states the proposition and does not prove it.

## Statement

The universe is `u`. The data are:

- a field `K : Type u`;
- a scheme `C` with a morphism `c : C ⟶ Spec K` such that
  `IsSmoothProperCurve c` (from `Langlands/AbelianScheme/CurveAlbanese.lean`):
  `c` is smooth of relative dimension one, proper and geometrically connected;
- a natural number `n` with `(n : K) ≠ 0`, that is, `n` is prime to the
  characteristic of `K` (this excludes `n = 0`).

The conclusion is that there is a field `K' : Type u` with a `K`-algebra
structure, finite (`Module.Finite K K'`) and separable
(`Algebra.IsSeparable K K'`) over `K`, such that, writing
`C_{K'} = pullback c (Spec.algebraMap K K')` for the base change of `C` to `K'`
and `c' = pullback.snd c (Spec.algebraMap K K') : C_{K'} ⟶ Spec K'` for its
structure morphism:

- `C_{K'}` has a `K'`-rational point: a morphism `s : Spec K' ⟶ C_{K'}` with
  `s ≫ c' = 𝟙`;
- there is an injective group homomorphism
  `φ : Multiplicative (Fin (2 * c.genus) → ZMod n) →* C_{K'}.Pic`, so the
  Picard group of `C_{K'}` contains a subgroup isomorphic to `(ℤ/nℤ)^{2g}`,
  where `g = c.genus`.

The genus is `AlgebraicGeometry.Scheme.Hom.genus` of the weil-conjectures
package, the `K`-dimension of the space `Γ(C, Ω¹_{C/K})` of global
differential forms. For a smooth proper curve it equals the arithmetic genus
`AlgebraicGeometry.Scheme.arithmeticGenus K C = dim_K H¹(C, 𝒪_C)`
(`AlgebraicGeometry.Scheme.genus_eq_arithmeticGenus`), which is the genus of
the Stacks Project (Algebraic Curves, Definition 8.1). The Picard group is
`AlgebraicGeometry.Scheme.Pic` of the same package: the isomorphism classes of
invertible sheaves of modules, with the group law
`AlgebraicGeometry.Scheme.Pic.instCommGroup` induced by the tensor product.

## Relation to the sources

The Stacks Project, chapter *Algebraic Curves* (tag 0BRV), version ed88ff78,
registered as `stacks-project-ed88ff78-algebraic-curves` (printed page numbers
equal PDF page numbers), Lemma 17.2 (tag 0CDU, printed p. 36): let `k` be a
field, let `n` be prime to the characteristic of `k`, and let `X` be a smooth
proper curve over `k` with `H⁰(X, 𝒪_X) = k` and of genus `g`.

1. If `g = 1`, there is a finite separable extension `k'/k` such that `X_{k'}`
   has a `k'`-rational point and `Pic(X_{k'})[n] ≅ (ℤ/nℤ)^{⊕2}`.
2. If `g ≥ 2`, there is a finite separable extension `k'/k` of degree at most
   `(2g − 2)(n^{2g})!` such that `X_{k'}` has a `k'`-rational point and
   `Pic(X_{k'})[n] ≅ (ℤ/nℤ)^{⊕2g}`.

The proof first finds a rational point over a finite separable extension
(Lemma 13.9, tag 0CD4, printed p. 29, for `g ≥ 2`; for `g = 1` a closed point
with separable residue field, which exists on every nonempty smooth variety),
then uses `Pic(X_{k̄})[n] ≅ (ℤ/nℤ)^{⊕2g}` over an algebraic closure (Lemma 17.1,
tag 0C1Z), its descent to a separable closure, and the fixed field of the
kernel of the continuous Galois action on this finite group.

The Lean statement covers every genus. For `g = 0` the group
`(ℤ/nℤ)^{2g}` is trivial and only the rational point is asserted. It exists
over a separable extension of degree at most `2`: a genus zero curve is a
plane conic (Algebraic Curves, Lemma 10.3, tag 0C6N, printed p. 20), which
acquires a rational point over such an extension, as used in the Stacks
Project, chapter *Semistable Reduction* (tag 0C2P), version ed88ff78,
registered as `stacks-project-ed88ff78-semistable-reduction`, Section 15
(tag 0CDK, printed p. 54).

The hypotheses of Lemma 17.2 hold for `c`: a smooth connected scheme over a
field is integral and a proper morphism is separated, so `C` is a curve in the
sense of the Stacks Project, and `H⁰(C, 𝒪_C) = K` because `C` is proper,
geometrically reduced and geometrically connected over `K`.

The Lean conclusion asks for an injective homomorphism from `(ℤ/nℤ)^{2g}` to
the Picard group rather than an isomorphism with its `n`-torsion subgroup.
The image of such a homomorphism lies in `Pic(C_{K'})[n]`, so the isomorphism
of Lemma 17.2 gives it. Conversely, `Pic(C_{K'})[n]` injects into
`Pic(C_{k̄})[n] ≅ (ℤ/nℤ)^{2g}` for an algebraic closure `k̄` of `K'`, so an
injective homomorphism is an isomorphism onto `Pic(C_{K'})[n]`; the Lean
statement does not assert this.

## Use

This is the first step of the proof of the semistable reduction theorem for
curves in the Stacks Project chapter *Semistable Reduction* (Theorem 18.1,
tag 0CDN, printed p. 58; reduction step at the beginning of Sections 16 and
17, tags 0CEG and 0CEI, printed pp. 55 and 57): one chooses a prime
`ℓ > 768 g` different from the residue characteristic of the discrete
valuation ring, passes to a finite separable extension over which the curve
has a rational point and full `ℓ`-torsion in its Picard group, and then proves
semistable reduction over every localization of the integral closure of the
discrete valuation ring at a maximal ideal. The Library's form of the theorem
is `Langlands.AbelianScheme.CurveSemistableReductionStatement`.
