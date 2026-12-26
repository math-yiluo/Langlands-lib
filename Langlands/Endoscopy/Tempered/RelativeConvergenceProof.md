# From relative weights to convergence

`Langlands.Endoscopy.Tempered.relativeConvergence` proves
`RelativeConvergenceStatement`. The filtration-preserving matrices form
an $E$-subalgebra. Restrict scalars to $F$ and use finite dimensionality to
see it is closed. Its inverse images in $G$ and $L$ are $P$ and $R_0$.
Conjugation by $P$ preserves each step since weight shifts add under
multiplication, for the matrix and its inverse.

With the entrywise maximum norm, the matrix algebra is a complete
ultrametric normed $F$-algebra. Use `subalgebraChart` to restrict the
exponential chart to $R_0$ and $P$. The lifting assertion in `relativeDensity`
allows `exponentialOrbit` to show that the orbit contains a neighborhood
of $x$ in $R_2$. Here the small conjugates are obtained using the chart
and the exponential of the negative parameter. The same chart gives the
modular character of $P$ by `exponentialModulus`, as the absolute
$F$-determinant on $R_0$.

Apply `weightedOrbitConvergence` to the closed embedding of $R_2$ into $L$.
Use the weight from `relativeDensity`, positive at $x$. Its transformation
law for the three simultaneous conjugation maps supplies exactly the
relation between the modular character and the absolute determinant on
$R_2$. This gives both conclusions for the specified measure.
