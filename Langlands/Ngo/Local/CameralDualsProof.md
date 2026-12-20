# Proof of the cameral dual calculation

`Langlands.Ngo.Local.cameralDuals` proves
[`CameralDualsStatement`](CameralDuals.md). This is the step from the
geometric component sequence to the duals in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.9, pp. 49–53, especially Propositions 3.9.2
and 3.9.7. It assumes `CameralComponentResult` and compatible central
sections.

The proof unpacks the given normalized branch `r` and residue map `s`.
It writes `y` for the generic evaluation and `b` for the composite of
the normalization map with `r`. By `normalizedAction_map`, the Weyl
action commutes with normalization, so the residue identity for `s ∘ r`
gives the same identity for `s ∘ b` on the image of inertia.

The full generic orbit, inertia formulas, Frobenius compatibility and
bijectivity of `weilLoop j` allow the proof to apply
[`arithmeticAction`](ArithmeticActionProof.md) at `y`. This gives
`HasPicardTransport` for every compatible choice of presentations in
its hypotheses. The branch's relabelling formula is retained separately.

The proof keeps the normalized model, its generic identification, the
greatest bounded points property and the discrete presentation. Its
geometric sequence computes classes by `f.comp (weilLoop j)`. Apply
[`componentDualSequence`](ComponentDualSequenceProof.md) to that
sequence using the centre formula on `b`, the classes computed by `f`
at `y` and the two hypotheses on the central sections. These sections
meet every special fibre component and give constant Weil points on
generic loops. This identifies the boundary image in the cocharacter
coinvariants and gives both diagonalizable duals with the original
component map and connected quotient.
