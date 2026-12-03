# Scalar eigenvalues of segment members and their ordered tensors

Let \(\Delta\) have base \(\rho\) of rank \(r_0>0\), start \(b\)
and positive step \(s\). The coefficient group is countable and
killed by a nonzero natural number \(e\). Take a field unit \(a\)
with residue-normalized absolute value less than one.

The central character of \(\rho\) acts by a nonzero scalar \(\chi\)
on the \(e\)-th power of the lifted scalar matrix \(aI_{r_0}\).
The determinant of the projected power has norm
\(x=(|a|^e)^{r_0}\), with \(0<x<1\). On `Δ.member j` the
same cover element acts by the scalar \(\chi x^{s(b+j)}\).
The map \(j\mapsto s(b+j)\) is strictly increasing and the real
power of \(x\) is strictly decreasing in its exponent. Multiplication
by the nonzero \(\chi\) preserves injectivity.

The second lemma applies
`IsGenuineMetaplecticTensorProduct.blockScalarPower_action` to a
family in which block \(i\) carries `Δ.member (word i)`. Its
central block power acts by \(\chi x^{s(b+\mathrm{word}(i))}\).
The same scalar function works for all such ordered families and
all inducing tensors satisfying the prescribed tensor criterion.
These calculations use the determinant twists of `KPSegment` and
separate the ordered families in Kaplan, Lapid and Zou,
Definition 7.1 and Proposition 7.2.
