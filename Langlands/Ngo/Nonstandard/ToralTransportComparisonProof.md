# Equivariance on toral functions and Weyl invariants

`Langlands.Ngo.Nonstandard.toralTransportComparison` proves
[`ToralTransportComparisonStatement`](ToralEquivariance.md). It gives the
algebraic compatibility used in the outer twist in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §1.12.5 and Lemma 1.12.6, pp. 24–25
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The comparisons $t$ on polynomial functions and $c$ on Weyl invariants are
given. We check one pair of automorphisms at a time over a commutative
ring $R$ in which the second index is a unit.

Write $F=\psi^*:X_{B,\mathbb Q}\to X_{A,\mathbb Q}$ and let $a_X,b_X$
be the actions on characters. By `CompatibleSquare` their rationalizations
satisfy $a_X F=F b_X$. The action `toralTransport` is the algebra map
induced by the integral action on characters. Hence
[`IdentifiesLinear.naturality`](ToralComparisonProof.md) gives
$$
  a(t f)=t(b f)
$$
for every polynomial $f$. Indeed, when $Fx=y$ with $x,y$ integral, both
sides send the linear form of $x$ to that of $a_X y$, since $F(b_X x)=a_X y$.
For any $x\in X_B$, the multiple $m_2 x$ satisfies this integrality test,
where $m_2=[F X_B:F X_B\cap X_A]$. Cancelling $m_2$ gives agreement on
all linear generators, which determines the two algebra maps.

For $f$ in the invariant subalgebra, `invariantTransport_val` identifies
the underlying polynomial of its translate with the translate of its
underlying polynomial. By `RestrictsToInvariants`, the corresponding
identity for $c$ and $t$ holds both at $f$ and at $b f$. Thus the equality
on polynomials at $f$ gives $a(c f)=c(b f)$ by injectivity of the inclusion.
