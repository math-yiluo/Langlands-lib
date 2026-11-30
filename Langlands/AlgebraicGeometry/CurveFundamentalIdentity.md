# The fundamental identity `Σ e_y f_y = n` and generic unramifiedness for finite morphisms of curves

Module `Langlands.AlgebraicGeometry.CurveFundamentalIdentity`.

## Statement

`Langlands.AlgebraicGeometry.CurveFundamentalIdentityStatement`: let `k` be a field, `X` and `Y`
integral `k`-schemes that are smooth of relative dimension one over `k`
(`SmoothOfRelativeDimension 1` for the structure morphisms), and `f : Y ⟶ X` a finite morphism
over `k` with `f (genericPoint Y) = genericPoint X`. Let `n = [κ(Y) : κ(X)]` be the degree of the
extension of function fields (`Module.finrank X.functionField Y.functionField` for the algebra
structure given by `f.functionFieldMap`). Then for every closed point `x` of `X`

`Σᶠ_{y ∈ Y, f(y) = x} e_y · [κ(y) : k] = n · [κ(x) : k]` in `ℤ`,

where `e_y = f.ramificationIndex y` is weil-conjectures' ramification index
(`AlgebraicGeometry.Scheme.Hom.ramificationIndex`, the order of vanishing at `y` of the pullback
of a generator of the maximal ideal of `𝒪_{X,f(y)}`) and `[κ(z) : k]` is
`AlgebraicGeometry.Scheme.Hom.degreeOver` of the structure morphism, the degree of the residue
field of `z` over `k` (with value `0` for an infinite extension).

The theorem `Langlands.AlgebraicGeometry.curveFundamentalIdentity` proves the statement.

The residue degree `f_y = [κ(y) : κ(x)]` satisfies `[κ(y) : k] = f_y · [κ(x) : k]`
(`Scheme.Hom.degreeOver_comp_eq` below), and `[κ(x) : k]` is finite and nonzero for a closed
point of a scheme of finite type over `k`. So the statement is the fundamental identity
`Σ_y e_y f_y = n` multiplied by `[κ(x) : k]`. The statement keeps the degrees over `k` because
the degree-weighted form is the one used for stalk ranks of direct images over a finite field.

## Source

J.-P. Serre, *Local Fields*, Chapter I, §4, Proposition 10 and its proof (printed pp. 14–15).
Let `A` be a Dedekind domain with field of fractions `K`, `L` a finite extension of `K` of degree
`n`, and `B` the integral closure of `A` in `L`, under Serre's hypothesis (F) that `B` is a
finitely generated `A`-module. For a nonzero prime `p` of `A`, `B/pB` is an `A/p`-algebra of
degree `n` and `Σ_{𝔓 | p} e_𝔓 f_𝔓 = n`, where `e_𝔓` is the exponent of `𝔓` in `pB` and
`f_𝔓 = [B/𝔓 : A/p]`.

In the statement above take an affine open `W ∋ x` of `X`, `A = Γ(X, W)` and `B = Γ(Y, f⁻¹W)`.
Since `f` is finite, `B` is a finite `A`-module, so (F) holds. The primes of `B` over the
maximal ideal `p` of `x` are the points `y` with `f(y) = x`; `e_𝔓` is the ramification index
`e_y` and `f_𝔓` the residue degree `[κ(y) : κ(x)]`. The Lean proof does not use that `B` is the
integral closure of `A`; it uses that `B` is finite and flat over `A` of rank `n`.

## Further results of the module

* `Langlands.AlgebraicGeometry.Scheme.Hom.degreeOver_comp_eq`: for `g : X ⟶ Y`,
  `f : Y ⟶ Spec k` and a point `x` of `X`, `[κ(x) : k] = [κ(g x) : k] · [κ(x) : κ(g x)]`, the
  last degree for the residue field map of `g` at `x` (the tower law
  `Module.finrank_mul_finrank`).
* `Langlands.AlgebraicGeometry.inertiaDeg_eq_finrank_residueFieldMap`: for a ring map
  `φ : A ⟶ B` and a point `q` of `Spec B`, Mathlib's inertia degree `q.inertiaDeg A` equals the
  degree of the residue field map of `Spec φ` at `q`.
* `Langlands.AlgebraicGeometry.Scheme.Hom.ramificationIndex_eq_ramificationIdx`: in the setting
  of the statement, for an affine open `W` of `X` and a closed point `y` of `Y` with `f y ∈ W`,
  `e_y` equals Mathlib's ramification index `Ideal.ramificationIdx` over `Γ(X, W)` of the prime
  of `Γ(Y, f⁻¹W)` corresponding to `y`.
* `Langlands.AlgebraicGeometry.Scheme.Hom.finsum_ramificationIndex_mul_degreeOver`: the
  identity of the statement, for fixed `k`, `X`, `Y`, `f` and a closed point `x`.
* `Langlands.AlgebraicGeometry.Scheme.Hom.exists_opens_ramificationIndex_eq_one` (generic
  unramifiedness): in the setting of the statement, if moreover `κ(Y) / κ(X)` is separable, there
  is an open `V` of `X` containing the generic point such that `e_y = 1` for every closed point
  `y` of `Y` with `f y ∈ V`. This is the geometric form of Serre, *Local Fields*, III §5, Thm. 1,
  Cors. 1–2, printed p. 53: almost all primes are unramified in a finite separable extension of
  Dedekind domains, the ramified ones being those that divide the discriminant. The Lean proof
  uses the openness of the unramified locus instead of the discriminant.

## Proof

The proof of `Scheme.Hom.finsum_ramificationIndex_mul_degreeOver` follows Serre's argument on
an affine neighbourhood of `x`, with Mathlib's version of the fundamental identity in place of
the decomposition of `B/pB`.

1. *Flatness and rank.* The Library theorem
   `Scheme.Hom.flat_of_apply_genericPoint_eq_genericPoint` (module
   `Langlands.AlgebraicGeometry.CurveFinitePullbackDegree`) gives that `f` is flat, and
   `Scheme.Hom.finrank_eq_finrank_functionField_of_apply_genericPoint` that `f.finrank` is `n`
   at every point of `X`.
2. *Affine neighbourhood.* The stalk `𝒪_{X,x}` is a discrete valuation ring
   (`Scheme.isDiscreteValuationRing_stalk_of_isClosed`). Choose a section `t` on an open
   `V ∋ x` whose germ at `x` is the generator of the maximal ideal used in the definition of the
   ramification index, and an affine open `W ∋ x` inside `V`. Its preimage `f⁻¹W` is affine and
   `B = Γ(Y, f⁻¹W)` is a finite flat `A = Γ(X, W)`-algebra. Comparing `Spec B → Spec A` with
   `f` over `W` (an open-immersion pullback square), `Module.rankAtStalk_eq` and
   `Ideal.finrank_fiber_eq_finrank` show that `B` has rank `n` over `A`.
3. *Fundamental identity for rings.* Mathlib's `Ideal.sum_ramification_inertia_eq_finrank`
   gives `Σ_{q over p} e(q|p) f(q|p) = n` for the prime `p` of `A` corresponding to `x`; the set
   of primes over `p` is finite (`Algebra.QuasiFinite.finite_primesOver`).
4. *Reindexing.* The map sending a prime `q` of `B` over `p` to its image in `Y` under
   `Spec B ≅ f⁻¹W ⊆ Y` is injective and its range is the fibre `{y | f(y) = x}`; so the
   `finsum` over the fibre becomes the finite sum over primes over `p`.
5. *Residue degrees.* For `q` over `p` with image `y`, `[κ(y) : k] = f(q|p) · [κ(x) : k]`, by
   `Scheme.Hom.degreeOver_comp_eq` applied to `Spec B → Spec A → Spec k`,
   `inertiaDeg_eq_finrank_residueFieldMap`, and invariance of degrees under the open immersions
   (`Scheme.Hom.degreeOver_comp_of_isIso`).
6. *Ramification indices.* `Scheme.Hom.ramificationIndex_eq_ramificationIdx` gives
   `e_y = e(q|p)`. Its proof: the point `f y` is closed (`f` is a closed map), so
   `𝒪_{X,f y}` and `𝒪_{Y,y}` are discrete valuation rings, `𝒪_{Y,y}` of coheight one, and the
   stalk map `𝒪_{X,f y} → 𝒪_{Y,y}` is injective because it is flat and local. With a section `t`
   on an open `V ∋ f y` whose germ is the generator of the maximal ideal used in the definition
   of the ramification index, `e_y = ord_y(f^♯ t)` (`Scheme.Hom.ramificationIndex_eq`,
   `Scheme.ord_algebraMap_stalk`), and `p 𝒪_{Y,y}` is the principal ideal generated by `f^♯ t`.
   Weil-conjectures' `Ideal.ramificationIdx_eq_ord`, applied to the localization `𝒪_{Y,y}` of
   `B` at `q`, identifies `e(q|p)` with this order of vanishing.

Multiplying the identity of step 3 by `[κ(x) : k]` and substituting steps 4–6 gives the
statement.

*Generic unramifiedness.* In `Scheme.Hom.exists_opens_ramificationIndex_eq_one` take an affine
open `W` of `X` containing the generic point, `A = Γ(X, W)` and `B = Γ(Y, f⁻¹W)`, a domain finite
over `A`. Mathlib's unramified locus `Algebra.unramifiedLocus A B` (the primes `q` with `B_q`
formally unramified over `A`) is open (`Algebra.isOpen_unramifiedLocus`). It contains the zero
ideal: `B_(0)` is isomorphic over `B` to `κ(Y)`, both being fraction fields of `B`
(`functionField_isFractionRing_of_isAffineOpen`), and `κ(Y)` is formally unramified over `A`
as the composite of the localization `A → κ(X)` and the finite separable extension
`κ(X) → κ(Y)`. The ramified locus `Z` is closed, so its image in `Spec A` is closed
(`PrimeSpectrum.isClosedMap_comap_of_isIntegral`), and the image does not contain the zero ideal,
because the only prime of the integral extension of domains `B` over the zero ideal of `A` is
the zero ideal (`Ideal.eq_bot_of_under_eq_bot`). The open `V` is the image in `X` of the
complement of this image. For a closed point `y` with `f y ∈ V` the prime `q` of `y` lies in
the unramified locus, so `e(q|p) = 1` (Mathlib's `Ideal.ramificationIdx_eq_one`) and `e_y = 1`
by step 6.

## Provenance

The proofs of `Scheme.Hom.ramificationIndex_eq_ramificationIdx` and
`Scheme.Hom.finsum_ramificationIndex_mul_degreeOver` are adapted from the proof of
`AlgebraicGeometry.Scheme.finsum_ord_eq_finrank` in weil-conjectures
(https://github.com/formal-arithmetic-geometry/weil-conjectures, commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`), file
`WeilConjectures/AlgebraicGeometry/Curve/SerreDuality.lean`, SHA-256
`d0beb93564749f0ada266c135ebc77de64528b7d6f14fa08cfa434501f4c7376`, Copyright (c) 2026 Claude,
Apache License 2.0 (`licenses/WeilConjectures/LICENSE`). That theorem proves
`Σ_{π(x) = y} v_x(π^♯ t) = d` for a finite flat morphism of curves over an algebraically closed
field with proper target. The adaptation drops properness and algebraic closedness, derives
flatness from the condition on generic points, and weights each point by the degree of its
residue field over `k`. The modification notice is in the header of the Lean file.
The adaptation also splits off the comparison of ramification indices as a separate lemma.
`Scheme.Hom.degreeOver_comp_eq`, `inertiaDeg_eq_finrank_residueFieldMap`,
`Scheme.Hom.exists_opens_ramificationIndex_eq_one` and the statement are new.

## Sources

- Jean-Pierre Serre, *Local Fields*, translated by Marvin Jay Greenberg, Graduate Texts in
  Mathematics 67, Springer, 1979, `serre-1979-local-fields`, Chapter I, §4, Proposition 10 and
  its proof, printed pp. 14–15, and Chapter III, §5, Theorem 1 and Corollaries 1–2, printed
  p. 53. SHA-256
  `109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`.

## Axioms

`#print axioms` for `curveFundamentalIdentity`, checked in the pinned environment, lists only
`propext`, `Classical.choice` and `Quot.sound`.
