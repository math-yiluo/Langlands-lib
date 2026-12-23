# Intersections of infinitesimal weight strings

`InitialWeightsStatement` concerns two Weil–Arthur blocks over the same
extension. Both have trivial Deligne action on their first factor. If a
single irreducible Weil class occurs in both infinitesimal multisets, then
the underlying Weil classes coincide and the two Arthur lengths have the
same parity. The two lengths can differ even when the multisets intersect.

This is an auxiliary statement for the residual support comparison in
AGIKMS, Lemma 7.2.2(2), pp. 122–124, used in §7.3. It comes from writing
each infinitesimal multiset as twists of a bounded Weil representation.
For a length \(n\), the powers of the half norm are \(n-1-2j\), with
\(0\le j<n\). Identifying the power at a common constituent would therefore
recover the parity of \(n\). This file states the comparison in terms of
`WeilArthurBlock`, independently of any packet or Jacquet hypothesis.
