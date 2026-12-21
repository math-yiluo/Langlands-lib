# The scalar in the twisted Euler formula for induction

`ComponentEuler.trace_of_expansion` computes the scalar used in
`ComponentFamily.TraceAgreement`. Suppose the parabolic is specified by a
stable set \(p\) of removed roots, the Levi degree is \(d\), and the ambient
degree is \(|p|+d\). Under the exactness and expansion hypotheses below the
twisted character of any realization of the ambient full terminal object
equals that of the target representation multiplied by
\[
  \operatorname{orientationSign}(a,p)\,\gamma .
\]
Here \(a\) is the involution of the ambient roots and \(\gamma\) measures
the discrepancy between the Levi terminal extension and the coefficient
used in the target. In particular, orientation and the choice of coefficient
extension enter separately.

## Assumptions on the representations

`ExactTerminal` asks for admissibility in each degree and at the terminal
object, exactness below the specified degree and vanishing of terms above
it. `terminal_trace` transports the twisted Euler identity `outer_identity`
along a full equivariant realization. The restriction and the operator at
the outside element are identified by `full_mem` and
`terminalExtension_epsilon`. A term uses the natural trace before its
orientation correction, so its signed weight is \((-1)^{\#\text{orbits}}\).

`Expansion` encodes three identities for each ambient test function. One
chooses a Levi test function and weights indexed by Weyl elements and sets
of simple roots. Each stable ambient term is a sum over minimal
representatives, with the weight depending only on the representative and
its simple intersection with the inducing Levi. For the longest
representative the weights are the stable Levi terms at the chosen test.
The Levi terminal twisted distribution there is \(\gamma\) times the
target twisted distribution at the original test. The definition requires
only the existence of these data. In applications one must justify the
geometric expansion, the matching of tests and the coefficient comparison.

## Cancellation

The simple indices \(B\) of the finite Coxeter system are identified with
the orbit representatives \(i\le a(i)\). `retained` selects those outside
a removed set. This reindexes stable removed sets by arbitrary subsets of
\(B\). The ambient weight becomes \((-1)^{|B|}\) times the usual sign of
the retained subset. `folded_sum` then applies `jacquet_weighted_sum`.
Only the longest representative remains. For \(J\) the retained indices
of \(p\), `levi_sum` reindexes its subsets by the stable removed sets of
the Levi, contributing a further \((-1)^{|J|}\).

The Levi Euler formula contributes \((-1)^d\). By `sign_shift` the three
signs together equal \((-1)^{|p|+d}\operatorname{orientationSign}(a,p)\).
Cancelling the ambient degree sign gives the asserted scalar.

This is an internal deduction motivated by AGIKMS (arXiv:2410.13504v3),
§4.2 and Appendix B, especially Theorem B.2.3(5), Proposition B.3.2(2a),
the remark following Corollary B.3.3 and the terminal complex in §§B.4–B.5.
The calculation is conditional on the stated data for the two complexes.
