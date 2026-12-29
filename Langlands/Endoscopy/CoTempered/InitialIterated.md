# Powers of a unitary induction column

In the initial case of AGIKMS (arXiv:2410.13504v3), the description of
Langlands data in Lemma 7.2.2 and the signs in §7.3 use length-one factors
on unitary cuspidal lines. `InitialIteratedStatement` is a derived calculation
for the repeated zero exponents in `InitialZeroTail.Split`. It allows any
fixed admissible unitarizable GL representation `S` over the p-adic field
with the indicated topology and valuation.

Use a table whose groups are second countable and unimodular. For each
listed Levi at the rank of `S`, assume the parabolic is closed with compact
left quotient, its projection is continuous and the radical is a limit of
compact subgroups. Let the linear operator `I` on natural multiplicity
vectors have the actual induction columns for `S` at every such Levi.

`InitialIterated.Stages` starts with the model of a label `q`. Each step
forms the external tensor of `S` with the entire preceding representation,
pulls it back along the listed Levi chart and applies normalized induction.
For any such sequence of length `m` from a unitarizable label, the resulting
representation is unitarizable and has `StarConstituents` given by
`I^m` applied to the unit vector at `q`. Thus it is admissible of finite
length, the coordinates at its group are its Jordan–Hölder multiplicities,
and the other coordinates vanish. At length zero this includes the original
label itself. The assertion is conditional on the indicated sequence of
Levis and identifies the representation obtained by those successive steps.
