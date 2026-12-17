# The toral part of an element centralizing the Kostant section

Module: `Langlands.Ngo.CameralToralPart`.

Setting: `k` a field, `G` an affine group scheme over `Spec k` with split pinning `p` and
maximal torus `T = p.torus`, `b` an action of `G` on its Lie algebra scheme representing
the adjoint action, `χ` a characteristic map and `ε` a Kostant section of `χ`. Write
`B = toralAlgebra k (characterLattice T)`, `R = toralInvariants k p.rootDatum` and `d` for
the root discriminant. A point `x : B →ₐ[k] A` of the toral cover is *regular* when
`x d` is a unit of `A`.

## Statements

- `exists_faithfullyFlat_pushout`: given `f : A →ₐ[k] A'` and a faithfully flat
  `f₁ : A →ₐ[k] A₁`, there are `i : A' →ₐ[k] A''` faithfully flat and
  `i₁ : A₁ →ₐ[k] A''` with `i ∘ f = i₁ ∘ f₁` (take `A'' = A' ⊗[A] A₁`).
- `IsToralTangent.eq_of_isSplitTorus`, `exists_isToralTangent`: on a split torus every
  point `x` of the toral cover is the coordinate point of exactly one tangent vector.
- `sectionValue p ε x`: the `A`-point `ε(x|_R)` of the Lie algebra; `sectionValue_comp`
  is its compatibility with change of coefficients.
- `IsSectionConjugator p ε x g`: `g ∈ G(A)` conjugates the tangent vector `ξ` with
  coordinates `x` to the section: `Ad(g) ξ = ε(x|_R)`. `IsSectionConjugator.map` transports
  it along `f : A →ₐ[k] A'`.
- For regular `x` and two conjugators `g, g'` of `x`:
  `IsSectionConjugator.exists_torus` gives `g⁻¹ g' ∈ T(A)`;
  `IsSectionConjugator.conj_eq` gives `g t g⁻¹ = g' t g'⁻¹` for every `t ∈ T(A)`;
  `IsSectionConjugator.toral_unique` gives `t = t'` whenever `g t g⁻¹ = g' t' g'⁻¹`.
- `IsSectionConjugator.exists_conj`: if `a ∈ G(A)` fixes `ε(x|_R)` under `b`, `x` is
  regular and `g` is a conjugator, then `a = g t g⁻¹` for some `t ∈ T(A)`.
- `exists_toralPart`: if `x` is regular and `a ∈ G(A)` fixes `ε(x|_R)`, there is
  `t ∈ T(A)` such that for every `f : A →ₐ[k] A'` and every conjugator `g` of `f ∘ x`,
  `f(a) = g f(t) g⁻¹`.

- `IsToralPart p ε x a t`: the property of `exists_toralPart`, that for every
  `f : A →ₐ[k] A'` and every conjugator `g` of `f ∘ x`, `f(a) = g f(t) g⁻¹`.
  `exists_isToralPart` restates `exists_toralPart`; `IsToralPart.map` transports the
  property along `f : A →ₐ[k] A'` (to `f ∘ x`, `f(a)`, `f(t)`); `IsToralPart.mul` gives a
  toral part `t t'` of `a a'` from toral parts `t` of `a` and `t'` of `a'`; and for regular
  `x`, `IsToralPart.unique` says that `a` has at most one toral part.

`exists_toralPart` holds although a conjugator need not exist over `A` itself: it exists
only after a faithfully flat extension. This is the fpqc-local identification, over the
regular semisimple locus, of the centralizer of the Kostant section with the maximal torus
used in Ngô, *Le lemme fondamental pour les algèbres de Lie*, 2.4.

## Proof

`exists_faithfullyFlat_pushout` uses that faithful flatness is stable under base change
(the Mathlib instance for `Module.FaithfullyFlat S (S ⊗[R] M)`); `i₁` is
`k`-linear by `Algebra.TensorProduct.tmul_one_eq_one_tmul`. The tangent statements follow
from the natural coordinate equivalence `toralTangent`.

`IsSectionConjugator.map` combines `IsToralTangent.map`, `toralVector_map`,
`Lie.vectorPoints_naturality` and `adjoint_naturality`. For `exists_torus`, the tangent
vector `ξ` of `x` is unique, `Lie.vectorPoints` is a bijection, so `g⁻¹ g'` fixes the
toral vector of `ξ`, and `ToralCentralizerStatement.fixed_iff` (with `toralCentralizer`)
places it in the torus. `conj_eq` follows since `T(A)` is commutative and the inclusion of
`T` is a group homomorphism on points (`MonObj.mul_comp`); `toral_unique` then cancels and
uses that the inclusion of `T` is a monomorphism. `exists_conj` rewrites `b` as the adjoint
action and applies `ToralCentralizerStatement.conjugate_iff`.

For `exists_toralPart`, `exists_faithfullyFlat_conjugator` gives a faithfully flat
`f₁ : A → A₁` and a conjugator `g₁` of `f₁ ∘ x`; `exists_conj` gives `t₁ ∈ T(A₁)` with
`f₁(a) = g₁ t₁ g₁⁻¹`. For two maps `α, β : A₁ → Z` agreeing on `A`, `α(g₁)` and `β(g₁)` are
conjugators of the same point, so `toral_unique` gives `α(t₁) = β(t₁)`; faithfully flat
descent of points (`AffinePointDescent.exists_affinePointMap_eq`) yields `t ∈ T(A)` with
`f₁(t) = t₁`. Given `f : A → A'` and a conjugator `g` of `f ∘ x`, pass to the faithfully
flat `i : A' → A'' = A' ⊗[A] A₁`: there `i(g)` and `i₁(g₁)` are conjugators of the same
point, so `conj_eq` gives `i(f(a)) = i(g f(t) g⁻¹)`, and
`AffinePointDescent.affinePointMap_injective` removes `i`.

`IsToralPart.map` composes the coefficient changes (`Lie.affineMap_comp`), and
`IsToralPart.mul` multiplies the two conjugation identities, using that `T(A') → G(A')` is
multiplicative (`MonObj.mul_comp`). For `IsToralPart.unique`, `exists_faithfullyFlat_conjugator`
gives a faithfully flat `f₁ : A → A₁` with a conjugator `g₁` of `f₁ ∘ x`; the two identities
at `(f₁, g₁)` and `toral_unique` give `f₁(t) = f₁(t')`, and
`AffinePointDescent.affinePointMap_injective` removes `f₁`.
