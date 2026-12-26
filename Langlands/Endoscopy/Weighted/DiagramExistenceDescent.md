# Galois descent of homomorphisms from their points

The module `Langlands.Endoscopy.Weighted.DiagramExistenceDescent` proves a
pointwise criterion for Galois descent of homomorphisms of affine group schemes,
used in the construction of rational diagrams for regular matching pairs.

## Statement

Let `F ⊆ K` be fields with `K/F` Galois and `K` algebraically closed (for instance a
separable closure of a perfect field). Let `X` and `Y` be affine group
schemes over `Spec F`, with `X` smooth. The theorem
`DiagramExistence.descend_of_points` says: a homomorphism

`f : baseChanged F K X ⟶ baseChanged F K Y`

whose action on `K`-points commutes with every `σ ∈ Gal(K/F)`, that is

`f(σ • x) = σ • f(x)` for all `x ∈ X(K)`,

is the base change of a homomorphism `f₀ : X ⟶ Y` over `F`:
`(GroupScheme.baseChange (algebraBaseMap F K)).map f₀ = f`.

The `K`-points `X(K)` are the Library's `X.affinePoints (CommAlgCat.of F K)`,
identified with the rational points of `baseChanged F K X` by
`GroupScheme.baseChangeCoeffEquiv`; `σ •` is the Galois action on coefficients.
The hypothesis `hf` is the commutation stated through this identification.

This is the classical Galois criterion for rationality of a morphism (Borel,
*Linear Algebraic Groups*, 2nd ed., AG.14, "Galois criteria for rationality"):
over an algebraically closed field a morphism of reduced schemes of finite type
is determined by its points, so the descent condition `σ^* f = f` can be tested
on `K`-points.

## Proof

The Library theorem `GroupScheme.Descent.GaloisHom.exists_hom` descends `f`
once, for every `σ`, the square

`(baseChange σ).map f ≫ (descentBaseChangeIso … Y).hom = (descentBaseChangeIso … X).hom ≫ f`

commutes, where `descentBaseChangeIso` is the canonical identification of the
`σ`-twist of `baseChanged F K X` with itself. The module proves this square in
three steps.

1. `points_comm` rewrites the hypothesis `hf` on coefficient points into the
   statement
   `rationalPoints.map f (rationalConjugate F K X σ t) = rationalConjugate F K Y σ (rationalPoints.map f t)`
   on rational points of the base change, using
   `baseChangeCoeffEquiv_rationalConjugate` (the definition of
   `rationalConjugate` as the transport of `σ •`).
2. `compat_of_descentBasePoint` is a statement over an arbitrary base `B`,
   arbitrary `b : Spec L ⟶ B` with `L` algebraically closed and arbitrary
   `a` with `a ≫ b = b`. If the source is reduced and locally of finite type,
   the target separated, the map `descentBasePoint` (pull back a point along
   `a` and identify by `descentBaseChangeIso`) is surjective on source points,
   and `f` commutes with `descentBasePoint`, then the square commutes. The
   proof compares both sides on rational points (`hom_ext_rationalPoints`, which
   needs the reducedness, finite type and separatedness) and unfolds
   `descentBasePoint`, using the naturality of base-change base points
   (`baseChangeSectionHom_comp_map`, restated as the private lemma
   `basePoint_comp_map`).
3. `compat_of_points` specializes step 2 to `b = baseMap F K` and
   `a = galoisBaseMap F K σ`. Reducedness of `baseChanged F K X` comes from
   smoothness over the field `K`
   (`SmoothReducedProof.isReduced_of_smooth_over_field`). By
   `rationalConjugate_eq_of_fst` and `descentBasePoint_fst`,
   `descentBasePoint` agrees with `rationalConjugate F K X σ`, which is
   bijective; this gives surjectivity, and step 1 gives the commutation.

`descend_of_points` then applies `Descent.GaloisHom.exists_hom`.

The intermediate lemmas are stated with `baseMap F K`, the form in which the
Library's rational-point lemmas are written; the descent theorem uses
`algebraBaseMap F K`, and the two squares agree definitionally.
