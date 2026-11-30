# The Weil-side count in the close range from (LD)

`Langlands.Henniart.laumonDeligneWeilCount` proves
`Langlands.Henniart.LaumonDeligneWeilCountStatement.{uK, uW}`. Assuming (LD),
for every \(p\)-adic field \(K\), positive rank \(n\) and Swan exponent
\(s<n e_K\), the refined Weil stratum \(W_K(n,s,f)\) has extended cardinality
\(\nu(n,f,s;q_K)\) for every \(f\). The field and representation universes
are independent. [Statement](HenniartWeilElementaryLayer.md)

The proof follows Proposition `prop:LDcount` of *The numerical local Langlands
correspondence for GL_n: counts on the two sides and the recommended route of
proof* (`operator-numerical-llc-route-2026-11-16`, `numerical-LLC-route.tex`,
lines 832–847, SHA-256
`b57ba9428a0d664d0c6beed75bbc2a2d0d73638718a8080c2f913b75acbbb3c8`).

For a fixed field \(L\), Lean applies `polarPartTruncatedUniqueness` with
\(q=q_L\), \(e=e_L\), and `T n s = weilTwistIrreducibleCount L (n - 1) s`.
The residue cardinality \(q_L=p^{f_L}\) is a prime power since \(f_L>0\).
The identity required by uniqueness comes from `weilTruncatedConductorCount`.
For each \(d\mid n\) the condition \(nt\le dj\) is equivalent to
\(t\le \lfloor dj/n\rfloor\) because \(n>0\). The bound \(d\le n\) gives
\(\lfloor dj/n\rfloor\le j\). Thus filtering \(\{0,\ldots,j\}\) gives
exactly the exponent range of `weilConductorCount` at each divisor, and Lean
identifies the sums. This gives \(T_L(n,s)=\tau(n,s;q_L)\) when \(s<n e_L\).
[Truncated uniqueness](HenniartPolarPartTruncatedUniquenessProof.md)
and [conductor count](HenniartWeilTruncatedConductorCountProof.md)

When \(f\ge1\), \(f\mid n\) and \(f\mid s\), `weilUnramifiedDescentCount`
reduces the result to the torsion-number-one count in rank \(n/f\) and Swan
exponent \(s/f\) over unramified extensions \(L/K\) of degrees dividing \(f\).
Equality of extension and residue degrees gives \(e_L=e_K\) by
`PadicField.ramificationIndex_eq_iff_extensionResidueDegree_eq`. Since both
divisions by \(f\) are exact, \(s<n e_K\) implies \(s/f<(n/f)e_L\) by
cancellation of the positive factor \(f\). Also \(n/f\ge1\), so the
torsion-number-one formula applies. If the conditions on \(f\) fail,
the first part of `weilUnramifiedDescentCount` gives the empty stratum and
`polarPartCount` is zero by definition.
[Unramified descent](HenniartWeilUnramifiedDescentCountProof.md)
