# Trace and first row on the elliptic orbit

To study the orbital terms in Kaletha, *Lectures on the Stable Trace Formula
with Emphasis on SL₂*, pp. 58–59, (2.5.1), use the [upper-right chart](ChartReduction.md).
The following coordinates and uniformity argument are derived directly from the
matrix model. For a normed field $F$, `upperChart` takes a trace $\tau$ and
first row $(A,y)$ with $y\ne0$ to
$$
 \begin{pmatrix} A&y\\ (A(\tau-A)-1)/y&\tau-A\end{pmatrix}.
$$
It returns the identity when $y=0$. The determinant condition gives uniqueness
on the chart. Division by $y$ is continuous there.

Suppose $f$ is a locally constant, compactly supported complex function on
$\mathrm{SL}_2(F)$, zero whenever $y=0$. In `upperChart_eventually_eq`, for
all matrices with trace sufficiently close to $\tau$, one can reset the
trace to $\tau$ keeping the first row fixed without changing $f$.
Indeed the projection of the closed support to the first row is compact
and misses $y=0$ by local constancy. Continuity and local constancy give a
uniform neighborhood over this projection. Outside it both values vanish,
including the exceptional case of the identity convention.

For $x\in\mathrm{SL}_2(F)$, `generatorRow d x` gives the first row $(X,Y)$
of the conjugate by $x^{-1}$ of the matrix with rows $(0,1),(d,0)$.
`embed_conjugate_row` computes the first row for $a+b\eta$ as
$(a+bX,bY)$. For nonsquare $d$, the quadratic norm of $(x_{22},x_{12})$
is $Y\ne0$ since the second column cannot vanish. Right multiplication by
[the lower unipotent](UnipotentAverage.md) with parameter $s$ sends
$(X,Y)$ to $(X+sY,Y)$ by matrix multiplication. Thus `generatorRow_ratio`
gives the translation law for $X/Y$ needed for unipotent averaging.
