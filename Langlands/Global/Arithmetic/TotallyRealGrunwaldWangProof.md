# Exact-exponent Grunwald–Wang character prescription

`totallyRealGrunwaldWang` proves `TotallyRealGrunwaldWangStatement`.
It extends finite-place characters killed by \(n\) to a Hecke character
killed by \(n\), with trivial infinite component, under
`HasFreeGrunwaldWangPlace`.

The proof uses the local power criterion to show that the product of the
prescribed characters is trivial on the preimage of the \(n\)-th powers
of the idèle class group. An idèle representing such a power differs
from the prescribed local tuple by a principal idèle. Projecting to a
place outside the prescription shows that the principal element is
an \(n\)-th power there. The local power criterion gives the same
conclusion at the prescribed places, where the characters kill
\(n\)-th powers.

For the local power criterion, the proof checks the prime-power
divisors of \(n\). The almost-everywhere descent theorems handle odd
prime powers and squares. `twoPower_local_descent` handles higher
powers of two using the free-place hypothesis, which passes to such
a divisor of \(n\).

The quotient of the idèle class group by its \(n\)-th powers is
profinite. The image of the prescribed local product in that quotient
is finite because its own \(n\)-th powers have finite index. The proof
finds an open subgroup of the idèle class group containing the
\(n\)-th powers whose preimage still lies in the prescribed character's
kernel. The character extension on the resulting finite quotient
is killed by \(n\). Evaluating on each local factor and on the
infinite factor gives the required component identities.

This is the power-intersection and character-extension argument in Artin
and Tate, *Class Field Theory* (2009), Chapter X, §2, Lemma 2 and
Theorems 4–5, pp. 77–80.
