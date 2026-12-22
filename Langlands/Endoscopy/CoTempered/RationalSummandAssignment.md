# Identifying an assigned full image on one summand

Let \(H\) be the open identity component of index two in the local
group. Fix the rational realization `E` of \(H\) and a matching signed
complex `C`. Suppose the restriction of the old irreducible model
\(\pi\) has rational rank \(t\). Write \(T\) for the signed terminal
quotient at \(|\Delta_H|-t\) and \(X\) for `M.sharp π`, the actual
representation in the assignment. For a character \(\chi\) trivial
on \(H\), `Matches.assignment` gives
\[
                 T(\pi)\simeq \chi\otimes X
\]
under either of the tests in `Assignment`. These tests separate the
two restriction cases in Appendix B of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin.

* `ExchangedDual` asks for nonzero proper subrepresentations of both
  restrictions paired by the signed connected Aubert class identity.
  The first source subrepresentation inherits rank \(t\) by
  `rank_of_injection`. The connected rank comparison and class identity
  identify the first terminal image. The two outside actions then give
  a full equivalence by `assignedPair`. The target admits a self-twist
  by the nontrivial quotient character, so either character works.
* For irreducible \(X|_H\), the test uses the class identity on the
  entire restrictions, the assigned character computation `M.Computes`,
  admissibility of the terminal image and its outer trace formula with
  correction \(\chi(\epsilon)\). `restrictedAssignment` gives an
  isomorphism on \(H\). Thus the terminal image is irreducible and the
  connected intertwiner is nonzero. `ComponentAssignment.assigned_iff`
  identifies the required extension from the outside tests.

In particular the second test keeps track of the sign in the outside
character formula even when the two choices of extension have the same
character on \(H\).
