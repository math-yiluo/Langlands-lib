# Inner automorphisms from the adjoint group preserve Haar measure (statement)

Module `Langlands.HarmonicAnalysis.AdjointInnerHaarStatement` contains one proposition
definition and no proof:

- `Langlands.HarmonicAnalysis.AdjointInnerHaarStatement` (universe parameter `u`).

Let `F` be a nonarchimedean local field and `p : G → G_ad` the adjoint quotient of a connected
reductive group `G` over `F`. Each `m ∈ G_ad(F)` acts on `G` by an automorphism `Ad(m)`. The
statement says that the induced automorphism of `G(F)` preserves every Haar measure on `G(F)`.

## Setting and notation from the Library

- `IsAdjointQuotient p` (module `Langlands.GroupScheme.Adjoint.Quotient`), for
  `p : G ⟶ Gad`, says that `G` is connected reductive and `Gad` is adjoint. It also says that
  `p` is flat, surjective and locally of finite presentation, that its kernel is the
  scheme-theoretic centre of `G`, and that `p` has the group and scheme quotient universal
  properties.
- `hp.innerAction` (module `Langlands.GroupScheme.Adjoint.InnerAction`) is the action of `Gad`
  on `G` by group automorphisms, descended from conjugation along `p`. By
  `IsAdjointQuotient.innerAction_act_lift`, a lifted point `p(h)` acts by `g ↦ h g h⁻¹`. For
  `m : rationalPoints Gad`, the map `hp.innerAction.act m` is a group automorphism of
  `G(F) = rationalPoints G`, with inverse `hp.innerAction.act m⁻¹`. In general it is not
  conjugation by an element of `G(F)`, because `G(F) → G_ad(F)` need not be surjective.
- `rationalPointTopology F G.X` (module `Langlands.AlgebraicGeometry.PointTopology.RationalPoints`)
  is the canonical topology on the `F`-points of the affine scheme underlying `G`. The statement
  uses it, as `Langlands.Plancherel.RationalNormKernelUnimodularStatement` does.

## Statement

**Data.** A universe `u`; a field `F : Type u` with `ValuativeRel F`, `TopologicalSpace F` and
`IsNonarchimedeanLocalField F`; group schemes `G, Gad` over `Spec F` and `p : G ⟶ Gad`.

**Hypothesis.** `hp : IsAdjointQuotient p`.

**Conclusion.** Give `rationalPoints G` the topology `rationalPointTopology F G.X`. Then for
every measurable structure making it a Borel space, every Haar measure `dg` on it
(`dg.IsHaarMeasure`) and every `m : rationalPoints Gad`,
`dg.map (hp.innerAction.act m) = dg`.

The push-forward `Measure.map` is the zero measure along a map that is not almost everywhere
measurable, so the equality also asserts that `hp.innerAction.act m` is almost everywhere
measurable. This map is continuous, since it comes from a morphism of `F`-schemes `G → G`.

## Mathematical justification

The proposition is a standard consequence of two facts.

1. **Modulus of an algebraic automorphism.** `G` is smooth over `F`, so `G(F)` is an
   `F`-analytic group. A Haar measure on `G(F)` is the measure `|ω|` attached to a nonzero
   left-invariant differential form `ω` of top degree; see A. Weil, *Adeles and algebraic
   groups*, Chapter II, §§2.2 and 2.4 (source `weil-1982-adeles-algebraic-groups`). For an automorphism `α` of
   `G` over `F`, the form `α^*ω` is again left-invariant, and its value at the identity is
   `det(dα_e) · ω_e`. Hence `α_*|ω| = |det(dα_e)|_F⁻¹ · |ω|`.
2. **Triviality of the determinant.** For `α = Ad(m)`, the differential `dα_e` is `Ad(m)`
   acting on the Lie algebra `𝔤` of `G`. The composite `det ∘ Ad : G_ad → 𝔾_m` is a character of
   the semisimple group `G_ad`, and a semisimple group has no nontrivial characters. So
   `det(Ad(m) | 𝔤) = 1` and `Ad(m)_* dg = dg`.

Both facts hold over every nonarchimedean local field, of characteristic zero or positive.

## Use

Take the measure on `G(F_v)` normalized so that a hyperspecial subgroup `K_v` has volume `1`.
For `K'_v = Ad(m_v)K_v` with `m_v ∈ G_ad(F_v)`, the proposition gives
`vol(K'_v) = (Ad(m_v)_* dg)(K'_v) = dg(K_v) = 1`. So the measures normalized by `K_v` and by
`K'_v` coincide. Families of hyperspecial subgroups that are conjugate place by place under the
adjoint group therefore define the same product measures on adelic points. This is the measure
comparison needed when one compares geometric coefficients for two such families, as in
C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, §VI.5.2,
property (1).

This file states the proposition and does not prove it.
