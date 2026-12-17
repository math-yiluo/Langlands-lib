# Bounds and measurability of the trace pairing

For an operator $S$ on a complex Hilbert space, `HasTracePairingBound S c`
means that $S$ is trace class, $c\ge 0$, and

$$
 |\operatorname{tr}(TS)|\leq \|T\| c
$$

for every bounded operator $T$. This formulation lets one estimate a
family with a common smoothing factor and a variable bounded operator.

If $X,Z:F\to H$ are Hilbert–Schmidt, `of_hilbertSchmidt` gives this bound
for $S=XZ^*$ with $c=\|X\|_{\mathrm{HS}}\|Z\|_{\mathrm{HS}}$ computed in
any given Hilbert basis of $F$. The Hilbert–Schmidt ideal laws and product
trace formula give trace class and express the pairing as an absolutely
convergent sum of $\langle Zb_i,TXb_i\rangle$. Cauchy–Schwarz on finite
partial sums bounds the sum of absolute values. The two sums of squared
norms are finite by basis independence. The trace-class factorization
and the adjoint law then supply some bound for every trace-class operator.

`IsTraceClass.aestronglyMeasurable_trace_comp` assumes almost everywhere
strongly measurable scalar matrix coefficients for $T(x)$ and proves the
same measurability for $\operatorname{tr}(T(x)S)$. Indeed $S$ is itself
Hilbert–Schmidt, so $\|Sb_i\|^2$ has countable support on a Hilbert basis
of $H$. The trace is the sum over this fixed countable set of the matrix
coefficients with vectors $b_i,Sb_i$. This argument applies without a
separability hypothesis on $H$.
