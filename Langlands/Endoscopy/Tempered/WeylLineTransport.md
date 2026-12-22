# Weyl lines across an isomorphism of groups

Module: `Langlands.Endoscopy.Tempered.WeylLineTransport`, namespace
`Langlands.Endoscopy.Tempered`.

## Setting

`G` and `H` are nonarchimedean locally compact groups in one universe, and `e : H ≃ₜ* G` is an
isomorphism of topological groups. `t : D'.Transport e D` says that `e` carries the parabolic
subgroup `D'` of `H`, its Levi subgroup and its unipotent radical onto those of `D` in `G`. `a`
is a Weyl lift from `D` to itself. The module `GenericIntertwining.ParabolicTransport` moves `a`
to `a.transport t t` and an operator `R` to `a.transportOperator t t π R`. The module
`GenericIntertwining.RealizesTransport` gives the homeomorphism
`a.transportQuotient t t : (a.transport t t).domain ≃ₜ a.domain` of Weyl quotients. Throughout,
`μ` is a measure on `a.domain` and `ν` one on `(a.transport t t).domain`, with
`hq : MeasurePreserving (a.transportQuotient t t) ν μ`.

The structure `WeylLine a μ π R K s S r` of `Tempered.WeylRestrictionStatement` concerns a line
`z ↦ π z` of representations of the Levi of `D` and operators
`R z : (D.ind (π z)).IntertwiningMap (D.ind (a.act (π z)))`. It has three fields:

- `integral`: for `z` in a punctured neighbourhood of `s`, `r z • R z` is given by the
  unnormalized Weyl integral of `a` for `μ`;
- `smooth`: each smooth functional for `π 0` is smooth for `π z` in a punctured neighbourhood
  of `s`;
- `regular`: for every family `f` of sections flat for the subgroup `K`
  (`GenericIntertwining.Flat`), every point `x` and every smooth functional `ℓ` for `π 0`, the
  function `z ↦ ℓ ((R z (f z)) x)` is meromorphic on `S` and continuous at `0`.

This is how AGIKMS (Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504), §1.8, reaches the operator at a
tempered point `0`. The operator is defined by the integral in a region of convergence, and is
continued meromorphically along the unramified line, tested on flat sections. The theorem
`weylRestriction` of `Tempered.WeylRestrictionProof` proves `WeylRestrictionStatement`. That
statement compares two `WeylLine`s at `0`, given the same normalizing scalar `r` on the same
line. It needs flat families of sections that agree, after a homomorphism `ι` of groups and a
linear map `p`, in a punctured neighbourhood of `s`.

## Declarations

- `transportLine t π`: the line `z ↦ (π z).comp t.leviEquiv` of representations of the Levi of
  `D'`, the restriction of the line `π` along the isomorphism `t.leviEquiv` of Levi subgroups.
  `transportLine_apply` unfolds it. The statements below use it for the line on `H`.
- `flat_transport t hL hf`: let `hL` say that `e` carries the subgroup `L` of `H` into `K`. Then
  a flat family `f` for `K` restricts along `e` to the flat family `z ↦ t.ind (π z) (f z)` for
  `L`.
- `flat_transport_symm t hf`: a flat family on `H` for `K.comap e` gives the flat family
  `z ↦ (t.ind (π z)).symm (f z)` on `G` for `K`.
- `WeylLine.transport hq h`: if `R` is a `WeylLine` for `a` and `μ`, then
  `z ↦ a.transportOperator t t (π z) (R z)` is a `WeylLine` for `a.transport t t`, `ν`, the line
  `transportLine t π`, the subgroup `K.comap e`, and the same `s`, `S` and `r`. The field
  `integral` comes from `Lift.hasWeylIntegral_transport`. The field `smooth` comes from
  `isSmoothVector_dual_comp_iff`. The field `regular` comes from the field of `h` for the family
  given by `flat_transport_symm`. Its functions of `z` are the same as those of the transported
  family.
- `WeylLine.transport_zero hq hS hs h0 hr hR hT hπ hcofinal hL hf`. The hypotheses are:
  - `R` is a `WeylLine` for `a` and `μ`;
  - `T` is a `WeylLine` for `a.transport t t` and `ν` on the line `transportLine t π`, for a
    subgroup `L` with `hL`, the same `s`, `S` and `r`;
  - `S` is preconnected and contains `s` and `0`;
  - `r` does not vanish in a punctured neighbourhood of `s`;
  - `transportLine t π 0` is smooth, and the Levi of `D'` has arbitrarily small compact open
    subgroups.

  Then, for every flat family `f` on `G` for `K`:
  - `T 0` agrees with `a.transportOperator t t (π 0) (R 0)` on the restriction
    `t.ind (π 0) (f 0)`;
  - for every extension `A` of `π 0`, the self-map of `T 0` formed with
    `a.transportExtension t (π 0) A` sends `t.ind (π 0) (f 0)` to the restriction of the self-map
    `a.selfMap (π 0) (R 0) A (f 0)`.

  The proof applies `weylRestriction` with `ι = e`, the radical isomorphism `t.radicalEquiv`, the
  measurable equivalence underlying `transportQuotient`, the projection `p` the identity, the
  family `f` on `G`, and the family `flat_transport t hL hf` on `H`. At each point `b` of `H` its
  two conclusions give the values at `b` of the two sides.
- `WeylLine.transport_zero_eq`: with the hypotheses of `transport_zero`, suppose every section
  for `π 0` is the value at `0` of a flat family for `K`. Then
  `T 0 = a.transportOperator t t (π 0) (R 0)`. Each section on `H` is `t.ind (π 0)` of a section
  on `G`.

## Use

At the tempered point `0` of a line, the transported value `a.transportOperator t t (π 0) (R 0)`
is a value of the meromorphic continuation on `H` (`WeylLine.transport`). It is also the value
at `0` of every other `WeylLine` on `H` on the same line with the same normalization
(`WeylLine.transport_zero_eq`). So an operator obtained on `H` by its own integral and
continuation can be replaced by the transport of the operator on `G`, including at points
outside the region of convergence. The self-maps then correspond by
`Lift.selfMap_transport`.
