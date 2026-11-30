# Commutativity of integral models of commutative groups

The module `Langlands.GroupScheme.IntegralModel.GenericCommutativity` proves one result.

- `Langlands.GroupScheme.IntegralModel.isCommMonObj_group`: let `R` be a domain with fraction
  field `K`, `G` a group scheme over `Spec K` and `M : IntegralModel R K G`. If `G` is
  commutative (`IsCommMonObj G.X`), then so is the model group `M.group`
  (`IsCommMonObj M.group.X`).

## Proof

The generic fibre `M.genericFibre` is isomorphic to `G` (`M.genericIso`), so it is
commutative; the private lemma `isCommMonObj_of_iso` transports commutativity along an
isomorphism of group schemes by comparing the multiplications on points
(`isoPointsEquiv`). The generic fibre is the image of `M.group` under the pullback functor
`P` along `Spec K → Spec R`.

Commutativity of `M.group` means that the multiplication `μ` equals the braiding followed by
`μ`. Both are morphisms from `M.group ⊗ M.group` to `M.group` over `Spec R`. The source is
flat over `R` (the model group is flat and the fibre product of flat morphisms is flat) and
the target is affine, hence separated. The Library's
`Langlands.AbelianScheme.genericFibre_map_injective` says that two such morphisms agreeing
after base change to `K` are equal. After cancelling the structure isomorphism
`LaxMonoidal.μ P` of the monoidal functor `P` (an isomorphism, so an epimorphism), the
images of the two morphisms under `P` are the multiplication of the generic fibre and the
braiding followed by it (`Functor.LaxBraided.braided_assoc`), which agree because the generic
fibre is commutative.

## Provenance

This is a standard consequence of the schematic density of the generic fibre in a flat
scheme over a domain; the module is an internal lemma of the Library, used to show that the
reductive quotients of models of tori are tori
(`Langlands.BruhatTits.IntegralModels.PositivePointsComparison`).
