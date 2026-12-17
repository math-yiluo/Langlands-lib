# Evaluation over a tower of algebras

Write $R$ for the invariant algebra and $B$ for the toral algebra.
A lift of the $R$-algebra $A$ is an $R$-algebra map $x:B\to A$.
`Cameral.evalAt` sends $b\otimes a$ to $x(b)a$. Composing a point of
the fixed Weil restriction with this homomorphism on units gives
`Cameral.evalPoint`, a character of the multiplicative version of the
lattice with values in $A^\times$. Evaluation commutes with a change of
coefficients $A\to C$ over $R$ by tensor induction.

`Cameral.IsComparison.evalAt` is the conjugation formula of
`Cameral.IsComparison` written for a prescribed tower $k\to R\to A$.
For this change of conventions, `lift_induction` uses the commutation
property of $x$ to identify the given $R$-algebra structure on $A$ with
the one used by `testAt`. With that structure the two evaluation maps
agree by definition. No flatness condition is imposed on the tower.
