# Successive approximations for full covectors

A tail bound \(B\) requires the entries of index \(j\ge r\) to lie in a
nilpotent ideal \(I\). `TailBound.step` strengthens this condition. If
\(r>0\), it decreases \(r\) by one. If \(r=0\), it replaces \(I\) by
\(I^2\). After finitely many steps the bound forces every entry to vanish.
Indeed, once the start is zero, the ideal after \(n\) more steps lies in
\(I^{n+1}\).

Let \(r',I'\) denote the new bound. In characteristic \(p\), for a nonzero
coefficient ring and inputs satisfying \(B\), the entries of index
\(j\ge r'\) of a finite sum reduce modulo \(I'\) to the sum of the entries.
For multiplication by \(a\in W(k)\), where \(k\) is a perfect base field,
the multiplier on that entry modulo \(I'\) is the zeroth coefficient of
\(\sigma^{-j}a\). The proof maps to the quotient. There the old tail
ideal has zero first or second power, respectively, so adjacent-window
stability reduces the desired entry to the zeroth Witt coordinate in the
window ending at that index. Consequently, matching these entries modulo
\(I'\) ensures that the difference satisfies the stronger bound. Varying
the Witt scalar across a sparse family preserves sparsity by the uniform
window formula.

This filtration is an internal way to apply `addWindow_stable` and
`smulWindow_stable` to the full covectors. The tail condition and the
stabilization of addition come from Fontaine, *Groupes p-divisibles sur
les corps locaux*, II, §1.5, Proposition 1.1, printed pp. 74–75
(`fontaine-1977-groupes-p-divisibles`, SHA-256
`72f60fd449eb18610d105d807e7cd21b596b7035fa99ae0743b1775f266202c8`).
