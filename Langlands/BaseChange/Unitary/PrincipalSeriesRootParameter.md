# Parametrizing a rank-one intertwining radical by a coordinate

Let `B` be Borel data `(M, U, P)` with opposite unipotent subgroup `Ū` of a topological group
`G`, and let `s` be a Weyl representative with intertwining radical
`U_s = U ∩ s Ū s⁻¹`. The lemma `mem_intertwiningRadical_iff'` unfolds membership:
`g ∈ U_s ↔ g ∈ U ∧ s⁻¹ g s ∈ Ū`.

Let `L` be an additive topological group, `E : L → G` and `κ : G → L` maps with

* `hEmem`: `E(a) ∈ U_s`; `hEadd`: `E(a + b) = E(a) E(b)`;
* `hκe`: `κ(E(a)) = a`; `hκmul`: `κ(u v) = κ(u) + κ(v)` for `u, v ∈ U`;
* `hκker`: for `u ∈ U`, `κ(u) = 0 ↔ s⁻¹ u s ∈ U`;
* `hbot`: `U ∩ Ū = 1`.

`param_coordinate` proves `E(κ(u)) = u` for every `u ∈ U_s`: the element
`u' = E(κ u)⁻¹ u` lies in `U_s` and has `κ(u') = 0`, so `s⁻¹ u' s ∈ U ∩ Ū = 1`.

`paramEquiv` is the resulting homeomorphism `L ≃ₜ U_s`, `a ↦ E(a)`, for `E` and `κ`
continuous, with inverse `u ↦ κ(u)`; `paramEquiv_apply` gives its value and `paramEquiv_add`
its additivity.

This is the standard parametrization of a root subgroup by the additive group of a field, in
the form used for the rank-one computation of the spherical function (Casselman, *The
unramified principal series of p-adic groups I. The spherical function*, Compositio Math. 40
(1980), §3); the module `PrincipalSeriesSplitStep` applies it to the similitude group.
