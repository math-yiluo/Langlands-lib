# The maximal pro-`p` quotient

Module `Langlands.Correspondence.Laumon.MaximalProPQuotient` (namespace
`Langlands.Henniart.Laumon`). It proves the basic properties of the maximal pro-`p` quotient
`maximalProPQuotient p G = G ⧸ maximalProPKernel p G` defined in
`Langlands.Correspondence.Laumon.ProPCoverComparison`, where `maximalProPKernel p G` is the
intersection of the open normal subgroups `U` of `G` for which `G ⧸ U` is a `p`-group. These are
the facts used in Katz, *Local-to-global extensions of representations of fundamental groups*
(Ann. Inst. Fourier 36 (1986)), (2.3.8), pp. 96–97: the quotient `G(p)` is a pro-`p` group, and a
continuous homomorphism from `G` to a discrete `p`-group factors uniquely through `G(p)`
(for the target `𝔽_p` this is (2.3.8.2), the comparison of the continuous `𝔽_p`-characters of
`G` and `G(p)`).

## `p`-group quotients

For a group `G` and normal subgroups `U`, `V`:

- `isPGroup_quotient_iff`: `G ⧸ U` is a `p`-group if and only if every `g : G` has a power
  `g ^ p ^ k` in `U`.
- `isPGroup_quotient_inf`: if `G ⧸ U` and `G ⧸ V` are `p`-groups, so is `G ⧸ (U ⊓ V)`: if
  `g ^ p ^ a ∈ U` and `g ^ p ^ b ∈ V`, then `g ^ p ^ (a + b)` lies in both.

## The kernel

For a topological group `G`:

- `mem_maximalProPKernel_iff` unfolds membership.
- `maximalProPKernel_le`: the kernel lies in every open normal `U` with `G ⧸ U` a `p`-group.
- `maximalProPKernel_le_ker`: if `Q` is a `p`-group and `ψ : G →* Q` has open kernel, then
  `maximalProPKernel p G ≤ ψ.ker`, because `G ⧸ ψ.ker` is a `p`-group (a `p`-power of `ψ g` is
  `1`). Only a topology on `G` is needed.
- `isClosed_maximalProPKernel`: the kernel is closed, as an intersection of open, hence closed,
  subgroups.

## Compact groups

Now let `G` be compact.

`isPGroup_quotient_of_maximalProPKernel_le`: every open normal subgroup `U` containing the
maximal pro-`p` kernel has a `p`-group as quotient. Proof: the closed, hence compact, complement
of `U` is covered by the complements of the open normal subgroups `V` with `p`-group quotient,
since their intersection lies in `U`. This family is directed (by `isPGroup_quotient_inf`), so
one `V` suffices (`IsCompact.elim_directed_cover`), that is `V ≤ U`. Then `G ⧸ U` is a quotient
of the `p`-group `G ⧸ V`.

The instance `totallySeparatedSpace_maximalProPQuotient`: `G(p)` is totally separated, so it is
Hausdorff and totally disconnected. Two distinct classes of `a` and `b` are separated by an open
normal `U` with `p`-group quotient and `a⁻¹ * b ∉ U`; the fibre over the class of `a` of the
continuous map `G(p) → G ⧸ U` to the discrete quotient is clopen, contains the class of `a`
and not that of `b`.

`isProPGroup_maximalProPQuotient`: for a prime `p`, `G(p)` is a pro-`p` group in the sense of
`IsProPGroup`. It is compact (a quotient of a compact space), Hausdorff and totally disconnected
by the instance above. An open normal subgroup `W` of `G(p)` has open preimage `U` in `G`
containing the kernel, so `G ⧸ U` is a `p`-group by the previous statement, and the `p`-power
criterion `isPGroup_quotient_iff` transfers to `G(p) ⧸ W`.

## Descent of homomorphisms

`existsUnique_continuousMonoidHom_maximalProPQuotient`: let `Q` be a discrete `p`-group and
`ψ : G →ₜ* Q` a continuous homomorphism from a topological group `G`. There is a unique
continuous homomorphism `χ : G(p) →ₜ* Q` with `χ (QuotientGroup.mk g) = ψ g` for all `g`.
The kernel of `ψ` is open (`Langlands.ProP.isOpen_ker_of_continuous`), so it contains the
maximal pro-`p` kernel; `χ` is the induced map `QuotientGroup.lift`, continuous for the quotient
topology. Uniqueness holds because `G → G(p)` is surjective. With
`Q = Multiplicative (ZMod p)` this is the comparison of continuous `𝔽_p`-characters.
