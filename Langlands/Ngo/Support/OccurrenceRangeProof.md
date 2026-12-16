# Reflecting the endpoints of an occurrence set

`Langlands.Ngo.Support.occurrenceRange` proves
[`OccurrenceRangeStatement`](OccurrenceRange.md). Write \(m=\inf O\) and
\(M=\sup O\) for the endpoints of the finite nonempty set \(O\) of integer
degrees. Finiteness bounds \(O\) in both directions, so `Int.csInf_mem`
and `Int.csSup_mem` give \(m,M\in O\).

Reflect \(M\) and \(m\) about \(s+d\). Both reflections lie in \(O\), so
`csInf_le` and `le_csSup` give
\[
  m\le 2(s+d)-M,\qquad 2(s+d)-m\le M.
\]
These inequalities give opposite bounds on the same sum, hence
\(m+M=2(s+d)\). Adding the amplitude bound \(M-m\ge 2(d-\delta)\)
gives \(2M\ge 2(s+d)+2(d-\delta)\). The ordinary degree bound at \(M\)
gives \(M-z\le 2d\). Together they yield
\[
  s+d+(d-\delta)\le M\le z+2d.
\]
Thus \(s-z\le\delta\). If \(s-z=\delta\), the two bounds coincide.
Lean uses `omega` for the integer arithmetic and rewrites \(z+2d\) as
\(M\) to conclude \(z+2d\in O\) from the original maximum membership.

This is the numerical step in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §7.3, pp. 115–116, in the proof of Theorem 7.3.1 and the deduction
of Proposition 7.2.2 from Proposition 7.3.2
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
Reflection, the ordinary degree bound and the amplitude estimate are hypotheses.
The equality case singles out the perverse degree whose ordinary degree is
\((z+2d)-z=2d\). The geometric construction of a local direct factor lies
outside this argument.
