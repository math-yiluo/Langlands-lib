# The unique character comparing two bounded extensions

`Langlands.Endoscopy.Real.boundedExtensionTwist` proves
[`BoundedExtensionTwistStatement`](BoundedExtensionTwistStatement.md).
This is the operator comparison underlying the choice of extension in
AGIKMS, Appendix E.1, (ECR) items (5)–(6), p. 196. The proof works for
any group $A$ acting on $G$ by automorphisms. Only the common restriction
$\pi$ to $G$ must be irreducible and unitary. The two extensions $P,Q$
act on its Hilbert space by bounded complex-linear operators.

Write $P_a=P(1,a)$ and $Q_a=Q(1,a)$. The semidirect product relation gives

$$
Q_a\pi(g)=\pi(\varphi(a)g)Q_a,\qquad
P_{a^{-1}}\pi(\varphi(a)g)=\pi(g)P_{a^{-1}}.
$$

Thus $P_{a^{-1}}Q_a$ commutes with every $\pi(g)$.
The bounded form of Schur's lemma,
`Langlands.Archimedean.exists_eq_scalar_of_unitary_commute`, makes this
product a scalar multiple of the identity. Multiplication on the left by
$P_a$ gives $Q_a=c(a)P_a$ for some $c(a)\in\mathbb C$.

Irreducibility includes nontriviality of the space. Each $P_a$ is a unit
in its operator algebra, hence nonzero. Lean uses `smul_left_injective`
to cancel this operator in an equality of scalar multiples. At the identity
this gives $c(1)=1$. For a product it gives $c(ab)=c(a)c(b)$ from

$$
c(ab)P_{ab}=Q_{ab}=Q_a Q_b=c(a)c(b)P_{ab}.
$$

The resulting monoid homomorphism lifts to a character
$\chi:A\to\mathbb C^\times$ by `MonoidHom.toHomUnits`, since $c(a^{-1})$
is an inverse for $c(a)$.

Finally $(g,a)=(g,1)(1,a)$, so $Q(g,a)=\pi(g)Q_a=\chi(a)P(g,a)$.
Evaluating this equality gives the asserted formula on vectors. Conversely,
for any other character satisfying that formula, evaluation at $(1,a)$ on
all vectors gives equality of the two scalar multiples of $P_a$ by operator
extensionality. The same cancellation identifies the character at every $a$.
