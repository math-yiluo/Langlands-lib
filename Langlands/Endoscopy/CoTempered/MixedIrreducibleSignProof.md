# The terminal sign for a single mixed block

`mixedIrreducibleSign` proves `MixedIrreducibleSignStatement`, the terminal
quotient formulation of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*
(arXiv:2410.13504v3, Proposition 4.5.1, p. 94) for \(\psi_0=\phi_0\boxtimes S_2\).

Let \(Z\) be the twisted Aubert complex of the source Arthur row on
\(\mathrm{GL}_N(E)\), and let \(A\) be Arthur's action on the swapped row.
The theorem `mixedIrreducibleTrace` identifies the alternating twisted
trace of \(Z\) through degree \(N-1\) with the twisted distribution of the
swapped row multiplied by
\(\beta=(-1)^{r(\psi_0)}\), written `MixedCross.sign lift X`.

The proof applies `mixedIrreducibleSignTraceReduction` to this identity.
The ordinary Aubert swap supplies a supporting block shape \(B\) and a
terminal quotient map \(q\) onto the swapped row in degree \(m=B.length-1\).
The terms above \(m\) vanish, so the same identity holds through degree
\(m\). On the irreducible admissible quotient it determines the signed
operator as \(\beta A\). Thus for a vector \(v\) with \(q(v)\ne 0\) the
degree-\(m\) operator \(T_m\) satisfies
\[
  q(T_m v)=(-1)^m\beta\, A(q(v)).
\]
This is precisely the witness for `MixedOperators.TerminalSign` with
scalar \(\beta\). The factor \((-1)^m\) comes from the last term of the
alternating trace.
