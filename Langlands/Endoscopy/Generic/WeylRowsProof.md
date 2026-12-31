# Proof of the common kernel formula for ordinary rows

`weylRows` proves [`WeylRowsStatement`](WeylRows.md). For a row
\(r=(y,X,Y)\) write
\[
 c_r(z)=\sum_{x\in X}\Delta(y,x)\widehat i_P(x,z),
 \qquad b_r(v)=\sum_{a\in Y}\widehat i_Q(a,v).
\]
The common kernel on the parameter space is \(k_r(w)=b_r((p\,w).y)\).

First, `linear` combines a
finite family of `Kernel.WeylSum` identities. Integrability holds
on each Cartan by finite summation. Interchanging the finite sums
and using linearity of the Cartan integrals gives the required value.
`weighted` applies this calculation to the kernel expansions at
all the points of an orbital row, with its individual weights
multiplied by a common scalar.

For a fixed row \(r\), `weight` verifies `RegularWeight` for the
target column \(b_r\). Local constancy follows by keeping the
first kernel argument fixed and intersecting finitely many
neighborhoods in the second argument. Stability is assumed, and
the sum of the individual bounds on a compact set bounds the column.
Continuity of the target parameter map then gives local constancy of
the kernel on the parameter space.

`reindex` identifies the source integrand in `weighted` with
`reverseSum`. At regular \(z\), instantiate `OrdinaryComparison`
with the given row and the reverse fibre and stable classes at
\(z\). Divide by the nonzero target Weil index and interchange
the sum over the stable class of the row with the sum over the
reverse fibre \(Z_z\). This gives
\[
 \frac{\gamma_P}{\gamma_Q}c_r(z)
 = \sum_{v\in Z_z} n_v^{-1}\Delta(v,z)b_r(v),
\]
where \(n_v\) counts the rational classes in the stable class of
\(v\). Multiplying by \(J_P(z,f)\) gives the integrand identity.
At a nonregular \(z\), `Kernel.J` and `reverseSum` vanish.

Apply the two parts of the assumed `Disintegration` with this weight to the
source expansion scaled by the quotient of Weil indices and to the
target expansion with scalar one. Finally use the given test maps
and their Fourier intertwining identities. This gives both integrability
clauses and the two integral formulas in [`RowKernel`](RowFourier.md).
Nonvanishing of both
indices follows from `ComparisonReduction.gamma_ne` and
`LieKernel.weil`.
