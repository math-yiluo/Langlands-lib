# Descent of the character space along a finite étale torsor

The second assertion of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Proposition 8.1.13, p. 140, compares the character spaces for
two nested lattices. `EtaleTransferStatement` isolates the finite
étale comparison. It uses separated finite type orbit schemes, as
required by `compactGroup`, and does not require the kernel to be
constant over the ground field.

Let \(k\) be a finite field and \(\ell\) an invertible prime. Suppose
that \(f:Q'\to Q\) is a finite étale surjection of commutative group
schemes. Let \(Q'\) act on \(Y'\), and \(Q\) on \(Y\), with
\(r:Y'\to Y\) finite and equivariant over \(f\).
`IsKernelTorsor` requires that \(r\) be étale and surjective and
that \(\ker f\) act simply transitively on its fibres on scheme tests.
For a lattice inclusion \(L'\subseteq L\), the intended \(r\) runs
from \(X/L'\) to \(X/L\), with kernel group \(L/L'\).

Write \(h= f(\bar k)\), \(D=\ker h\), and \(E=\overline{\mathbf Q}_\ell\).
The first conclusion identifies the image of `geometricCompactMap`,
the proper pullback \(r^*\) after base change to \(\bar k\).
It states that \(r^*:H^i_c(Y_{\bar k},E)\to H^i_c(Y'_{\bar k},E)\)
is injective, has image the \(D\)-invariants, and commutes with
Frobenius and the translations matched by \(h\).

For each character \(\chi:Q(\bar k)\to E^\times\), the second
conclusion gives linear equivalences
\[
 e_i:H_c^i(Y'_{\bar k},E)_{\chi\circ h}\ \longrightarrow\
 H_c^i(Y_{\bar k},E)_\chi,\qquad r^*e_i(v)=v.
\]
The displayed identity and injectivity determine \(e_i\) uniquely.
The equivalences intertwine restricted geometric Frobenius operators
whenever these are defined. No invariance of an arbitrary character
under Frobenius is presumed.

The descent mechanism is the finite étale trace. Over \(\bar k\)
the fibre product \(Y'\times_Y Y'\) decomposes into the graphs of
the elements of \(D\). Pulling back the trace gives the sum of their
pullbacks, while trace after pullback is multiplication by \(|D|\).
Division by \(|D|\) is available in \(E\). An inflated character is
trivial on \(D\), so its vectors descend. Surjectivity of \(h\)
and equivariance impose all the downstairs eigenvalue equations.
The module gives the statement of this comparison.
