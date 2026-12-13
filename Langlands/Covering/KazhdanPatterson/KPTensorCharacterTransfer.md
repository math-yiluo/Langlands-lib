# Comparing characters on open cosets

`TensorCharacter.transfer` compares admissible representations \(\pi\) of
\(G\) on \(V\) and \(\rho\) of \(H\) on \(W\). Both groups are Hausdorff,
locally compact and totally disconnected. Let \(i:S\to G\) and \(b:S\to H\)
be open embeddings of a locally compact second countable topological group.
Suppose an isomorphism \(V^k\simeq W^d\) identifies the coordinatewise
actions at \(i(s)x\) and \(b(s)y\) for every \(s\). For \(k>0\) and a real
\(m\) with \(km=d\), a local character value \(c\) of \(\rho\) at \(y\)
gives the value \(mc\) of \(\pi\) at \(x\).

Fix any Borel Haar measure on \(G\). Its pullback under \(s\mapsto i(s)x\)
is Haar on \(S\). By Haar uniqueness `match_measure` rescales a Haar measure
on \(H\) so its pullback under \(s\mapsto b(s)y\) agrees. This choice is
allowed because the character hypothesis holds for every Haar measure.

Extend a Schwartz–Bruhat test on \(S\) by zero along each coset embedding.
For each matrix entry of the isomorphism, `entry` tests equality of the
intertwined integrated actions against all algebraic linear functionals.
The resulting scalar integrals agree by the pullback identity. Summing
over input coordinates gives conjugate operators on the finite powers.
The lemma `copies` writes a coordinatewise operator as a sum using coordinate
projections and inclusions. Cyclicity of the finite-rank trace gives one
copy of the original trace per summand. Conjugacy thus identifies \(k\)
times the first character distribution with \(d\) times the second on the
extended tests. Pulling the local value back to the identity of \(S\),
cancelling \(k\), and using the open embedding criterion for local values
gives the claim on \(G\).

`transfer_subgroup` applies this comparison to an open subgroup \(N\le H\)
with \(H\) second countable. A continuous open homomorphism \(\varphi:N\to G\)
that is injective on an open subgroup \(U\le N\) embeds \(U\) openly in
\(G\). The other embedding is inclusion in \(H\). For any \(y\in N\), an
equivalence of the finite powers over \(N\) supplies the required identity
by evaluation at \(sy\) for \(s\in U\), with \(x=\varphi(y)\).
