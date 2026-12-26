# Central characters and the local epsilon bound

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.3, p. 1233, deduce (8) by passing to elliptic representatives
modulo proper induction, then using the split central character and the
level of the epsilon function. VIII.4.4, pp. 975–977, gives the
exceptional domain, epsilon identity and cuspidality. The Schwartz
assertion is VIII.4.4 (6), p. 978. By VIII.1.7 (3)–(4), p. 951, this
means rapid decay of the height coefficients for each **tempered**
twisted representation and gives the Fourier expansion for those
representations. Neither `Unitary` nor `Reduction` imposes temperedness.
The Lean premise `Schwartz.IsSchwartzClass` explicitly requires decay
for every trace in the chosen family \(E\), so applying it beyond the
tempered case requires an additional estimate.

`EpsilonBound.Statement` first asserts that rapid decrease tested by
real linear forms on the realized twisted height group implies absolute
summability there. The ambient space consists of functions on all
twist-invariant rational characters. It need not have finite dimension.
The finite set of coordinates relevant to summability comes from the
character lattice.

The second assertion concerns \(q=\epsilon_{\tilde M}(f)\) on the
nonarchimedean orbital quotient. It uses the normalized constant terms
of `SourceLevi` and the unitary representations of `PadicTraceBound`.
`Cuspidal` means that the orbital integrals of \(q\) vanish on all
proper Levi charts at points strongly regular in both spaces.
`induced` is the span of linear forms pulled back through the proper
constant terms. In particular the character of a proper induction
belongs to this span whenever its trace is the inducing character
applied to the corresponding constant term.

`Reduction` records the inputs about a family \(\Omega\) and a chosen
set \(E\) of representatives. The characters in \(U\) of the rational
points of the fixed split centre form a finite set. For each
\(\pi\in\Omega\) some \(\rho\in E\) has the same scalar action there
through a member of \(U\), and the difference of their traces belongs
to `induced` after multiplying the second trace by a scalar of modulus
one. For each character in \(U\) and compact open subgroup, only
finitely many members of \(E\) with that character have nonzero fixed
vectors. Elliptic representatives in the argument of X.7.3 are the
intended application. Ellipticity itself is unnecessary once these
properties hold.

Under these hypotheses and Schwartz decay for the traces in \(E\),
the absolute coefficient sequences on \(\Omega\) are summable and take
only finitely many values. Consequently a single constant bounds the
absolute trace of \(q\) for every member of \(\Omega\) and every
imaginary twist. This gives the two inputs of the second part of
`PadicTraceBound.Statement` and its estimate. Finiteness of the
representations in \(\Omega\) themselves is not asserted.
