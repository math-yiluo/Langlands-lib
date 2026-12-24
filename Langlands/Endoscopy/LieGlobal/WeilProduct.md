# Weil indices in rational diagonal coordinates

Let \(k\) be a totally complex number field and \(\psi\) a continuous
nontrivial unitary additive character of \(\mathbb A_k\) trivial on \(k\).
For each finite place \(v\), put \(\psi_v=\psi\circ\iota_v\) using the
[additive inclusion](../../Global/AdelicCoordinateInclusions.md) of \(k_v\).
Choose a finite index type \(I\) and nonzero coefficients \(d_i\in k\).
The function `diagonalPhase` is the phase
\[
 q_v(x)=\psi_v\left(\frac{1}{2}\sum_{i\in I}d_i x_i^2\right)
 \qquad(x\in k_v^I).
\]
Here the coefficients in each completion are the images of the same
rational coefficients under \(k\to k_v\).

`WeilProductStatement` asserts that \(q_v\) is a
[character of second degree](../../Theta/WeilIndex/Defs.md) at every
finite place and that its Weil index satisfies
\[
 \gamma(q_v)=\prod_{i\in I}\gamma\big(t\mapsto\psi_v(d_i t^2/2)\big).
\]
There is a finite set \(S\) of finite places such that \(\gamma(q_v)=1\)
for \(v\notin S\) and \(\prod_{v\in T}\gamma(q_v)=1\) for every finite
set \(T\supseteq S\) of finite places.

This is the product of Weil constants used in Waldspurger,
*Le lemme fondamental implique le transfert* (1997), §1.1, p. 154 and
§10.11, p. 229, expressed in diagonal coordinates. The totally complex
hypothesis allows the product to run over finite places alone. Passing from
an invariant pairing on a Lie algebra to such coordinates is a separate step.
