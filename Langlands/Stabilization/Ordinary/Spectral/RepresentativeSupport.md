# Component support of spectral transfer

Arthur, *A stable trace formula I*, §7, p. 101, uses an adelic
transferred test in (7.11) for the discrete distribution and a
fixed-level test in (7.12) for the unitary distribution. The radius
terms in §10, pp. 141–142, (10.14), also use a fixed-level transfer.
The convention is that of §4, pp. 61–65. Outside the ramified set
the hyperspecial subgroup fixes the local normalization. The finite
product (4.4) enters the centrally projected matching sum (4.9).
The link's `TransferData` supplies the matching relation. Component
restriction, quotient lifting and the evaluations below introduce
no additional scalar.

This module checks how a restriction on component support
passes through the representative constructions in `DiscreteTransfer`
and `InvariantTransfer`. No support restriction is imposed on the
source tuple.

## Adelic tests

`targetSpan` is the supremum of the ranges of the adelic target maps.
`mem_targetSpan_of_project` first shows that this subspace
contains the span defining the transfer kernel. For any
source test, `nonempty_matching` gives a level realization and a
matching target tensor. Its adelic image and any test projecting to
the transferred class have the same class in the quotient.
Their difference thus belongs to `targetSpan`, so the representative
does too. `representative_mem_targetSpan` specializes to the chosen
section. `representative_mem` passes to any subspace \(W\) containing
the images of all the level tensors.

For a fixed component, take \(W\) to be the kernel of projection
to that component. Extension to adelic tests acts componentwise.
Thus `representative_zero_at` applies wherever the level target maps
vanish. `character_zero_at` uses linearity of the section of the
central projection and the zero integrated operator to show vanishing
of the character of every representation on that component.

## Level tests

For any `InvariantTuple`, suppose the test vanishes away from a
designated component. `test_off` shows that the identification with
the invariant test space preserves its zero components.
The ordinary fixed-radius, full invariant and unitary distributions
on this tuple
therefore reduce to the single indicated component. Each proof
uses linearity of the corresponding component form. The `Link`
specializations apply these results to the image of a target tensor
assuming the level target map has the given support.

## Scope of the links

The tuple lemmas allow several components. For the two `Link`
specializations, the effective domain depends on `Auxiliary`. In
the version at Library commit `02292c71dcb685e40239bb3a675a14d4dfda69e4`,
`Auxiliary.subsingleton_index` and the designated index make the
target a singleton by `E.levels.group` or `E.group`. There is no
distinct component on which to test vanishing in that version.
For an auxiliary family with several components the level support
hypothesis must be verified from the target maps. No bound on the
number of components is used in the proofs.
