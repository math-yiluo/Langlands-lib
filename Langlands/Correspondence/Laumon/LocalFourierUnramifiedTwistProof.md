# The local Fourier transforms commute with unramified twists

The module `Langlands.Correspondence.Laumon.LocalFourierUnramifiedTwistProof` proves
`LocalFourierUnramifiedTwistStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierUnramifiedTwist`) as `localFourierUnramifiedTwist`,
at the universe of the finite field. This is the Library's derived formulation of the
compatibility of the local Fourier transforms with unramified twists observed by Henniart (1988),
§4.3, printed p. 510; the statement's Markdown page explains its scope (every additive character
`ψ`, every phase, every compatible system `S`).

For every finite field `k`, prime `ℓ ≠ char k`, additive character `ψ` of `k`, phase `φ`,
compatible system `S : LocalFourierSystem k`, unramified `ℓ`-adic character `χ` of the absolute
Galois group of `k((t))` and arithmetic lisse sheaf `V` at the origin, let `L` be the unramified
line of `χ` pulled back to the punctured origin trait. The theorem gives an isomorphism `τ` from
the degree-one local Fourier stalk of `V ⊗ L` to that of `V` such that, for every `σ'`, `τ`
carries the action (through `S`) of the restriction of `σ'` to the henselian end on the first
stalk to `χ(σ')` times its action on the second (`IsTwistedIntertwining`).

## Proof

The theorem is the implication `localFourierUnramifiedTwistReduction`
(`Langlands.Correspondence.Laumon.LocalFourierUnramifiedTwistReductionProof`, proving
`LocalFourierUnramifiedTwistReductionStatement`:
`LocalFourierBaseLineTensorStatement → LocalFourierUnramifiedTwistStatement`) applied to
`localFourierBaseLineTensor` (`Langlands.Correspondence.Laumon.LocalFourierBaseLineTensorProof`),
which proves its premise `LocalFourierBaseLineTensorStatement`
(`Langlands.Correspondence.Laumon.LocalFourierBaseChange`): for one compatible system, the local
kernel of `C ⊗ L|_η` is naturally identified with the local kernel of `C` twisted by the pullback
of `L`, and through this identification every trivialization of the line at the closed point
induces an isomorphism from the stalk complex of `F(V ⊗ L)` to that of `F(V)` multiplying the
arithmetic action by `χ` (`IsChartUnramifiedTwist`). The implication passes from this
isomorphism of stalk complexes to the degree-one stalks and from that system to every compatible
system `S`; its Markdown page describes these steps.
