# Hilbert induction from a normal subgroup of finite index

For a normal subgroup \(H\) of finite index in \(G\), use the Hilbert direct
sum of one copy of the inducing space \(E\) for each element of \(G/H\).
These coordinates are the values of a coinduced function at the chosen
representatives \(s(q)\). The right translation action has coordinates
\[
  (\operatorname{Ind}(\pi)(g)x)_q
    = \pi\bigl(s(q)g s(q\bar g)^{-1}\bigr)x_{q\bar g}.
\]
The element in parentheses lies in \(H\), and its multiplication identity
gives the action law. This is the coinduction construction of
`Representation.coind`, expressed in finite Hilbert coordinates as in
`IndexTwoInduction`.

The action is unitary when the inducing action is unitary. The inner product
is a finite sum and right multiplication permutes the summands. For an
open \(H\), continuity on \(H\) follows coordinatewise from the conjugation
maps \(h\mapsto s(q)h s(q)^{-1}\) and joint continuity of the inducing
action. Each open coset of \(H\) transports this continuity by a bounded
operator of the induced action.
