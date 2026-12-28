# Isotypic projectors over a field

In `Langlands.Compact.SmoothMaschke`, let `ρ` act on `V` over `k` and let `τ`
be a simple representation of the same group `P` on `U`. The field, group
and carriers may lie in different universes. The construction is algebraic.
It applies in particular to smooth representations once semisimplicity
of the group-algebra module has been established.

## The projector

`isotypic τ ρ` is the supremum of the ranges of all intertwiners from `τ`
to `ρ`. Its underlying vector space is the sum of their linear images
(`toSubmodule_isotypic`). Passing along the order isomorphism between
subrepresentations and group-algebra submodules preserves suprema. The
intertwiners correspond bijectively to module maps, with the same ranges.
Thus `CompactSplitting.isotypicComponent_eq_iSup_range` identifies this sum
with the module isotypic component in `asSubmodule_isotypic`.

Assume `IsSemisimpleModule k[P] ρ.asModule`. `projector τ ρ` transports
`KFiniteDual.IsotypicProjection.projection` through the equivalence of
module maps and intertwiners. The complement is the sum of the other
isotypic components. The module results give `range_projector`,
`projector_idempotent`, preservation of every subrepresentation
(`projector_mem_of_mem`) and naturality for an intertwiner between two
semisimple representations (`projector_natural`). Idempotence gives the
identity on the image and hence on every vector `f u` coming from `τ`
(`projector_of_mem`, `projector_apply_intertwiner`). An equivalence of
simple sources identifies both the component and its complement, giving
`projector_eq_of_equiv`.

For inequivalent simples `τ` and `δ`, every intertwiner from `τ` to `δ`
vanishes by simplicity. Hence `projector τ δ` vanishes too. By naturality,
`projector τ ρ` kills each image of `δ` in `ρ`, so the composite with
`projector δ ρ` is zero (`projector_orthogonal`). This argument works even
when a simple endomorphism division algebra is larger than `k`.

## Decomposition and testing equality

`block ρ c` is the subrepresentation corresponding to a nonzero module
isotypic component `c`. This indexing counts each occurring component once.
`block_eq_range` realizes it as the projector range for a simple
subrepresentation, by transporting the defining simple submodule through
`NormalRestrictionOrbit.subrepresentationAsModuleEquiv`. Mathlib's
`sSupIndep_isotypicComponents` and `sSup_isotypicComponents` give an internal
direct sum. Its additive summation map is the same on the carrier `V`,
which gives `isInternal_block`. Classical decidable equality suffices for
the direct sum index. This also covers the zero representation, with empty
index set.

`intertwiner_ext f g` reduces equality to agreement on simple
subrepresentations. The kernel of the difference then contains the sum of
all simple submodules, which is the entire source. The target can be arbitrary.

## Origin

This is an algebraic generalization of the isotypic decomposition in
David Renard, *Représentations des groupes réductifs p-adiques*, French
version dated 9 July 2026, IV.1.1, Corollary and proof, printed p. 88
(PDF p. 94, `renard-2026-representations-groupes-reductifs-padiques`,
SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`).
There the representations are complex and smooth for a compact totally
disconnected group. The image of the evaluation map there is the sum of
the images used here, since pure tensors span. The general-field projector
and its laws follow from the module results above. No multiplicity formula
by division of vector-space dimensions is asserted.
