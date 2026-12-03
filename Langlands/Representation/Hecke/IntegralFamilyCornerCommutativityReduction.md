# Corner commutativity of integral families from the hyperspecial case

Module `Langlands.Representation.Hecke.IntegralFamilyCornerCommutativityReduction`, namespace
`Langlands.Hecke.IntegralFamilyCorner`. Its main theorem

```
theorem integralFamilyCornerCommutativity_of_hyperspecial
    (h : HyperspecialCornerCommutativityStatement.{uF}) :
    IntegralFamilyCornerCommutativityStatement.{uF}
```

derives commutativity of the Hecke corners of an integral family at almost every finite place.
It takes commutativity of the hyperspecial Hecke corners over nonarchimedean local fields as
an input at the same universe. [Integral-family statement](IntegralFamilyCornerCommutativityStatement.md)
[Hyperspecial statement](HyperspecialCornerCommutativityStatement.md)

## Comparison of integral families

In `eventually_le_of_integral_of_absorbing`, let `K v` and `L v` be subgroups of `G(F_v)` at the
finite places `v` of a number field `F`, where `G` is an affine group scheme over `F`. Assume
that for every regular function `a` on `G`, at almost every finite place, `a` takes integral
values on all of `K v`, and that every adelic point `g` has `g_v ∈ L v` at almost every finite
place. Then `K v ≤ L v` at almost every finite place.

At each place where `K v ≤ L v` fails, choose `k_v ∈ K v \ L v`. At all other places, including
the archimedean ones, take `k_v = 1`. The first hypothesis gives `IsAdelicFamily` because each
`k_v` belongs to `K v` at finite places. The function `AdelicGroupPoints.glue` produces an
adelic point with these local components by `atPlace_glue`. The second hypothesis puts its
components in `L v` at almost every finite place, so only finitely many inclusions fail.

## Transport of corners

- `corner_mul_comm_of_equiv` uses a topological group equivalence `d : G₁ ≃ₜ* G₂` carrying a
  Haar measure `m` to `ν` and the compact open subgroup `U` onto `V`. Multiplicativity and
  injectivity of `cornerCoordinateEquiv` transfer commutativity from `HeckeAlgebra.Corner m U`
  to `HeckeAlgebra.Corner ν V`. [Coordinate transport](CornerCoordinateTransport.md)
- `measurePreserving_map_symm` proves that `d` carries `ν.map d.symm` to `ν` by
  `Measure.map_map` and `d ∘ d.symm = id`.
- `corner_mul_comm_of_comap` applies these lemmas to the preimage open subgroup `V.comap d`
  with underlying subgroup `I`. The preimage is compact because `d` is a homeomorphism, and
  the measure `ν.map d.symm` is Haar by `ContinuousMulEquiv.isHaarMeasure_map`.
  Commutativity for this preimage and Haar measure gives commutativity for `V` and `ν`.

## The local step

In `corner_mul_comm_of_model`, let `S` be a finite set of finite places,
`M : ModelData (O_S) F (𝟙 G)` a good model datum for the identity of `G`
(`Langlands.GroupScheme.IntegralModel.ReductiveParabolicSpreading.ModelData`), `v ∉ S`, and `U` a
compact open subgroup of `G(F_v)` whose underlying subgroup is
`IntegralModelCompletions.subgroup F S v M.ambient`. The hyperspecial input gives
commutativity of the corner of `U` for every Haar measure on `G(F_v)`.

Equip `F_v = FiniteCompletion F v` with `FiniteCompletion.valuativeRel v`. It is a
nonarchimedean local field by `FiniteCompletion.isNonarchimedeanLocalField`. The base change `G_v`
of `G` to `F_v` is connected reductive (`connectedReductiveFieldExtensionStatement`). The model
`Mv = IntegralModelCompletions.canonicalModel F S v M.ambient` of `G_v` over the valuation ring
of `F_v` has connected reductive special fibre (`canonicalModelData_specialFibre`), so the
hypothesis `h` gives commutativity of the corners of every compact open subgroup of `G_v(F_v)`
(rational-point topology, Borel σ-algebra) with underlying subgroup `Mv.integralPoints`, for
every Haar measure. The point comparison `baseChangeCoeffContinuousMulEquiv` is a topological
group equivalence from `G_v(F_v)` to `G(F_v) = PlaceGroupPoints F G (.inr v)`.
The lemma `mem_coefficientIntegralPoints_iff` identifies the image of `Mv.integralPoints`
with `canonicalSubgroup F S v M.ambient`, which is the underlying subgroup of `U` by
`canonicalSubgroup_eq_subgroup` and the given equality. This supplies the subgroup
comparison for `corner_mul_comm_of_comap`.

## The reduction

1. `W v = FiniteTypeIntegralFamily.subgroup F G v` is the Library's fixed integral family. It
   satisfies uniform integrality (`FiniteTypeIntegralFamily.eventually_uniform_integral`) and
   absorbs every finite adelic point (`eventually_projection_mem`), hence every adelic point
   (`atFinitePlace_eq_finite`). Applying `eventually_le_of_integral_of_absorbing` in both
   directions, with uniform integrality and adelic absorption for `U`, gives
   `(U v).toSubgroup = W v` at almost every finite place.
2. `IntegralIwasawaFamily.goodModelData F G hG G (𝟙 G) hG.isParabolicSubgroup_id` gives a finite
   set `S` of places and a good model datum over the `S`-integers.
   `IntegralModelCompletions.eventually_subgroup_eq` gives
   equality of `W v` with the image of the model's integral points for almost every `v ∉ S`.
3. At every place with these equalities and `v ∉ S`, `corner_mul_comm_of_model` gives
   commutativity of `Corner (μp v) (U v) (hU v)`.

## Provenance

The derivation uses the Library's adelic gluing and integral model comparisons. In Getz–Hahn,
*An Introduction to Automorphic Representations* (2024), Proposition 2.4.8 shows that a model
gives hyperspecial subgroups at almost all places, and Proposition 2.4.10 gives independence
of the restricted product from the model (both printed p. 61, PDF p. 78). Theorem 5.5.2
(printed p. 147, PDF p. 162) supplies the local input. Registered source
`getz-hahn-2024-automorphic-representations`.
