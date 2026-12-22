# Simultaneous transfer for the longest pieces

This is an internal calculation for the single-piece case of AGIKMS,
Appendix B, Proposition B.3.2(2a). The problem is to use one test on
the outside of the full Levi for both the stable terms of the terminal
complex (§§B.4–B.5) and the assigned inducing representation (§4.2).

## Normalized induction

Write \(K,K'\) for the identity components and \(\theta,\theta'\) for
conjugation by the respective outside involutions. `InductionChart`
specifies a closed \(\theta\)-stable subgroup \(P\) of \(K\) with compact
left quotient, a continuous open homomorphism \(p:P\to K'\) intertwining
the conjugations, and a \(\theta'\)-invariant character \(\chi\) of
\(K'\) with open kernel. `induced` uses smooth induction from
\((\chi\otimes\pi)\circ p\). The intended application takes the
normalizing character for the opposite parabolic. The result allows any
character with the indicated properties.

For a twisted extension of \(\pi\) with operator \(A\), `normalized`
uses the same operator after twisting. The induced `operator` sends
\(v(x)\) to \(A(v(\theta^{-1}x))\). `Matches` asks for an equivalence
from the given representation to this induced model under which the
given operator acts by that formula.

`exists_transfer` uses `BaseChange.twistedInducedTest` with the order
bound two. It multiplies the resulting test on \(K'\) by \(\chi\) and
applies `twistedDistribution_twist_eq_comp`. This gives `Transfers`,
an equality of twisted traces for all admissible inducing pairs in the
specified universe for which the induction is admissible. The Haar
measure on \(K'\) must also be right invariant. `Matches.trace`
transports the equality across the given equivalence.

## Stable terms and the assigned coefficient

`term_involutive` checks the square of the natural transport on a
stable term directly. On evaluation at a group element, the argument
undergoes two inverse conjugations. On a representative of the Jacquet
quotient the two operators act by the square of the outside element.
Together with covariance this gives `termExtension` before the
orientation sign.

`InducedModels` requires `Matches` for every longest piece with its
corresponding stable term, and for the target representation with the
assigned Levi representation. `longestTransfer_of_induced` applies
the common transfer to these pairs. `exists_outer_lift` extends its
test by zero and translates by the outside element. For the assigned
coefficient `character_of_vanish_on` identifies the twisted trace with
the full character on this test, using the restriction of the full
Levi Haar measure. This proves `LongestTransfer`.

`geometricTerms_of_models` combines the transfer with the filtration
trace calculation in `ComponentFiltration`. It requires the orbit
filtrations and the indicated representation equivalences with their
action on values. It does not construct the parabolic geometry that
supplies them.
