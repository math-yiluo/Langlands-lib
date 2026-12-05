# Proof: the per-map Whittaker intertwiner premise at a real place

Module `Langlands.Global.RankinSelberg.RealPlaceWhittakerIntertwinerProof`. The theorem

```lean
theorem Langlands.Global.RankinSelbergGlobal.realPlaceWhittakerIntertwiner :
    RealPlaceWhittakerIntertwinerStatement.{u}
```

proves `Langlands.Global.RankinSelbergGlobal.RealPlaceWhittakerIntertwinerStatement` (module
`Langlands.Global.RankinSelberg.RealPlaceWhittakerBridge`) at an arbitrary universe `u` of the
number field, with no hypotheses.

## The statement

Let `F` be a number field with compact adele quotient, `ψ` a unitary additive character of the
adeles `𝔸_F` that is trivial on `F`, `T` an actual cuspidal realization of `GL_(r+1)` over `F`
(`Automorphic.CuspidalOperatorRealization F r`), `w` a real place of `F` at which the component
of `ψ` is the standard real character scaled by a nonzero real `a`, written `ψ_a`
(`LocalFactor.Archimedean.realScaledCharacter a`; the hypothesis is
`IsRealAdditiveComponent ψ w.1 w.2 a`), `d`
a list of real blocks, `A` a `(𝔤, K)`-map at `w` from the `O(r+1)`-finite standard module
`Automorphic.realStandardKFinite (r + 1) d` into the space of `T`
(`T.realization.IsRealPlaceMap w d A`), and `b` a finite adelic point of `GL_(r+1)`. Write
`W_x` for the global Whittaker function `cuspWhittaker F T ψ.complex x` of a vector `x` of `T`, and
`ι_w(g)` for the adelic point `realPlacePoint F (r + 1) w g` of `g ∈ GL_(r+1)(ℝ)`.

The statement asserts two things:

1. there is a `ℂ`-linear map `B` from the standard module to functions on `GL_(r+1)(ℝ)` with
   `B f = (g ↦ W_(A f)(ι_w(g) b))` for every `f`, and `B` satisfies
   `IsRealWhittakerIntertwiner r d a B`;
2. the same holds with `ψ` replaced by its inverse `ψ⁻¹` (that is, `cuspWhittaker F T ψ.complex⁻¹`)
   and `a` replaced by `-a`.

`IsRealWhittakerIntertwiner r d a B` (module `RealLocalWhittakerModel`) has five clauses: each
`B f` transforms on the left under the upper unipotent group by the generic character
`realWhittakerCharacter a`; each `B f` is smooth on `GL_(r+1)(ℝ)`; each `B f` is bounded by
`C * realMatrixHeight g ^ N`; `B` commutes with right translation by the compact group
`Archimedean.unitaryCompact ℝ (r + 1)`; and `B` carries the right derivative of `f` along each real
matrix direction `X` to the right derivative of `B f` along `X`.

## Proof as implemented

The proof is the single term

```lean
realPlaceWhittakerIntertwinerReduction realPlaceWhittakerAnalytic
```

of two Library theorems.

1. `realPlaceWhittakerIntertwinerReduction` (module `RealPlaceWhittakerBridge`) proves
   `RealPlaceWhittakerIntertwinerReductionStatement.{u}`, the implication
   `RealPlaceWhittakerAnalyticStatement.{u} → RealPlaceWhittakerIntertwinerStatement.{u}`.
   Its proof first shows that `ψ` and `ψ⁻¹` are standard additive characters
   (`isStandardAdditiveCharacter_of_unitary`, `Unfolding.isStandardAdditiveCharacter_inv`) and
   that their components at `w` are `ψ_a` and `ψ_(-a)` (`realComponent_complex`,
   `realComponent_complex_inv`). For each of the two characters it then applies
   `exists_restriction_isRealWhittakerIntertwiner`, which builds the linear map
   `B f = (g ↦ W_(A f)(ι_w(g) b))` from the additivity and homogeneity of the global Whittaker
   integral (`UnramifiedWhittaker.cuspWhittaker_add`, `UnramifiedWhittaker.cuspWhittaker_smul`)
   and checks the five clauses:
   - the left unipotent character is `realPlaceRestriction_mul_left` (module
     `RealPlaceWhittakerEquivariance`);
   - smoothness and polynomial growth are the first two clauses of the analytic premise for the
     vector `A f`;
   - equivariance under the compact group is `realPlaceRestriction_rightTranslation` (module
     `RealPlaceWhittakerEquivariance`), which uses the compact clause of `IsRealPlaceMap`;
   - for the derivative clause, the Lie clause of `IsRealPlaceMap` identifies `A` of the right
     derivative of `f` along `X` with the real-place Lie action of `1 ⊗ X` on `A f`, and the
     third clause of the analytic premise identifies the Whittaker restriction of that vector
     with the right derivative of `B f` along `X`.
2. `realPlaceWhittakerAnalytic` (module `RealPlaceWhittakerAnalyticProof`) proves
   `RealPlaceWhittakerAnalyticStatement.{u}` without hypotheses: for a standard additive
   character `χ`, every vector `x` of `T`, every real place `w` and every finite adelic point
   `b`, the restriction `g ↦ W_x(ι_w(g) b)` (Whittaker function for `χ`) is smooth, has
   polynomial growth for `realMatrixHeight`, and the Lie action at `w` of a real direction `X`
   on `x` has as restriction the right derivative along `X`. It is
   `realPlaceWhittakerAnalytic_of_smoothGrowth realPlaceWhittakerSmoothGrowth` (modules
   `RealPlaceWhittakerDerivative` and `RealPlaceWhittakerAnalyticProof`): smoothness and growth
   come from the place-independent regularity of `ArchimedeanWhittakerRegularity` and the
   determinant bound of `RealPlaceDeterminantGrowth`, and Lie compatibility is derived from
   smoothness by differentiating the Whittaker function along a one-parameter subgroup at `w`.

The theorem depends on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Declarations

- `realPlaceWhittakerIntertwiner : RealPlaceWhittakerIntertwinerStatement.{u}` (theorem).

## Provenance

The statement is an internal formulation of the Library: it is the per-map premise of
`RealPlaceWhittakerModelReductionStatement` and of
`RealPlaceFunctionalEquationIntertwinerReductionStatement` (module `RealPlaceWhittakerBridge`),
and its page cites no source of its own. The mathematical content is that restricting global
Whittaker functions of a cuspidal representation to `GL_(r+1)(ℝ)` at a real place gives an
intertwining map of the archimedean component into its space of smooth, moderate-growth
Whittaker functions for the local component of the additive character. This file adds no
argument of its own; the proof is the composition described above.
