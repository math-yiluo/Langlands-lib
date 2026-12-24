# Local factors of the finite-adelic Weil index

Let \(k\) be a number field. Let \(\psi\) be a continuous nontrivial
unitary additive character of the adeles, trivial on the diagonal copy of
\(k\). For a finite place \(v\), write \(\iota_v\) for the
[additive inclusion](../../Global/AdelicCoordinateInclusions.md)
of \(k_v\) in the adeles with all other components zero.
Then `localHalfPhase` is \(q_v(x)=\psi(\iota_v(x^2/2))\).
On the finite adeles write \(q_f(x)=\psi(0,x^2/2)\).
Both formulas use the image of the rational scalar \(1/2\).

`PhaseFactorizationStatement` asserts that each \(q_v\) is a
[character of second degree](../../Theta/WeilIndex/Defs.md).
There exists a finite set \(S\) of finite places such that
\(\gamma(q_v)=1\) for every \(v\notin S\) and, for **every** finite set
\(T\supseteq S\) of finite places,
\[
 \prod_{v\in T}\gamma(q_v)=\gamma(q_f).
\]

This is the factorization step in deriving the product of Weil constants
used by Waldspurger, *Le lemme fondamental implique le transfert* (1997),
§1.1, p. 154 and §10.11, p. 229. It uses only the finite part of the
character. Real places are allowed and the equation leaves the value of
\(\gamma(q_f)\) unspecified.
