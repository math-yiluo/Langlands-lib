# Inversion of the trivial-datum expansion

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Definition 16.5 (p. 152) defines stable subtraction
using the proper parameters of the trivial Levi datum. For the deduction
of (16.2.3) in Lemma 16.14 (p. 154), it is useful to invert the full
expansion only on the subsystems needed for a given ambient group.

In a finite `CorootSystem` with fixed Levi root set $M$, `reconstruct`
evaluates a function $S$ on the children of $R\supseteq M$ and sums over
all elliptic parameters of the trivial Levi datum with their centre
coefficients. This uses the full quotient parameter set at each node.
`reconstruct_eq` erases the identity class from the finite sum. Its child
is $R$ and its coefficient is one, since both centre indices are one.
The remaining terms are precisely those in `StableTower.trivial_expansion`,
so `reconstruct_stable` gives the ordinary input back.

Conversely `stable_of_reconstruct` supposes that the full sum gives $J(R)$
for every $R$ in a family closed under proper elliptic children. On this
family $S$ equals the stable subtraction applied to $J$. Well-founded
induction on root count identifies the proper terms, leaving just the
identity term. This permits one to test a proposed splitting formula by
reconstruction, without a hypothesis on the stable values outside the
family.
