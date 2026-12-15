# Computing a truncated trace from convolution rows

The row representation of convolution in
`GroupSchemeQuotientL2CompactPart` motivates an internal criterion for
factored kernels on a measurable cutoff set. Let $A,C:E\to L^2(X,\mu)$
be bounded operators from a separable complex Hilbert space, and take
inner products linear in the second variable. `HasCutoffRows A k D`
means that $k$ is square integrable on $D$ and that for each $z\in E$,
$Az(x)=\langle k(x),z\rangle$ almost everywhere on $D$. Write $m$ for
the rows of $C$ and $\chi$ for multiplication by $1_D$.

For measurable $D$, `HasCutoffRows.trace` proves that $\chi A C^*\chi$
is trace class, that the row pairing is integrable on $D$, and that

$$
\operatorname{tr}(\chi A C^*\chi)=\int_D \langle k(x),m(x)\rangle\,d\mu(x).
$$

## Proof

The global version `HasL2Rows.trace` uses the square norms of the rows
as integrable bounds for the evaluation functionals. This gives the
Hilbert–Schmidt property for both operators. For an orthonormal basis
$b_i$ of $E$, separability gives a countable index set, so both row
representations hold almost everywhere simultaneously on this basis.
Parseval identifies the pairing with the series of
$A b_i(x)\overline{C b_i(x)}$. The arithmetic mean of the squared
absolute values of the two factors bounds each summand in absolute
value. Integrating and using the Hilbert–Schmidt sums justifies the
interchange of integral and series. Cyclicity for a product of two
Hilbert–Schmidt operators identifies the result with the trace of $A C^*$.

Applying this argument to the rows extended by zero off $D$ proves the
cutoff version, using self-adjointness of the indicator operator. Restricting
the domain to a complete subspace projects the rows orthogonally onto that
subspace by `HasCutoffRows.submodule`.
