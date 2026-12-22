# Stability of the distinguished terms

In the rearrangement of Arthur, *A stable trace formula I. General
expansions*, §10, p. 139, the quasi-split contribution involves stable
terms of the group and its Levis. This module derives the needed vanishing
on stably null tests for `StableLevel.contribution` from test-function and
support conditions. It uses the linear expansion of endoscopic distributions
in §5, (5.3), and the product evaluation law in `UnramifiedEllipticCoefficients`.

`Enlargement.StableTensor` requires the tensor of a stably null test at
$V$ and any test at the extra places to be stably null, and requires every
extra-place basis distribution to be nonzero. A distinguished occurrence
with `StableSource` has a stable enlarged product distribution. Evaluating
on a tensor whose second factor detects the extra-place distribution and
cancelling this nonzero value proves stability of its first factor
(`stable_factor`). In the full group `project_stable` then uses the fact
that projection gives the original basis vector on the same part and zero
on any other part.

For a Levi, `StableRestriction` requires existence of a stably null constant
term for every stably null test and concentration of unipotent induction on
the chosen part $p$. The converse support condition on the terms contributing
to $p$ comes from `IdentityParts.induction`. In `indΔ_stable`, expand the
transfer row of a stable index in the ordinary basis of its part. Away from
the unipotent part, all projected induced vectors vanish. On the unipotent
part, concentration reduces the sum over all target parts to the one value
at $p$. The constant-term identity and the basis representation formula
identify the result with evaluation of the stable index on a stably null
constant term, hence with zero.

`image_stable` combines these two cases and `stableVector_stable` sums them.
`contribution_apply` proves vanishing on every test for a non-quasi-split
group and on stably null tests for a quasi-split group. The local conditions
in `StabilityInputs` are needed only in the latter case.
