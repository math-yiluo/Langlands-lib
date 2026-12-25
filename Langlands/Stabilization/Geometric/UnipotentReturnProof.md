# Recovering the original unipotent coefficients

`unipotentReturn` proves `UnipotentReturnStatement`. The argument
separates the rearrangement of the enlarged expansion from uniqueness
of the coefficients at the original places.

Let \(c_L(x)\) be the proposed expression for \(a_L(x)\). Substitute
the splitting hypothesis into the expansion with coefficients \(b\).
The indices now include \(M\le L\le G\). For each \(G\), first sum
over \(L\le G\) and then over \(M\le L\). To justify this, write
\([M,G]\) as the part of the lower interval of \(G\) above \(M\),
interchange the two finite sums, and use transitivity to remove the
redundant condition \(M\le G\).

At fixed \(L\), interchange the finite orbit sums and use

\[
  \frac{W_M}{W_G}=\frac{W_L}{W_G}\frac{W_M}{W_L}.
\]

The factor \(W_L\) cancels by nonvanishing of the weights. The result
is exactly the original expansion with \(c\) in place of \(a\).

It remains to compare two expansions on the same tests. Induct on
\(G\) in the Levi order, which is well founded because the lower
intervals are finite. For each test \(f\), the terms indexed by
\(M<G\) agree by induction. Cancel their sum and simplify
\(W_G/W_G=1\). This leaves equality of the two combinations of
\(J^G_G(x,f)\) for every \(f\). Regard this as equality of functions
of \(f\) and use linear independence to obtain \(a_G(x)=c_G(x)\)
for every orbit index \(x\).
