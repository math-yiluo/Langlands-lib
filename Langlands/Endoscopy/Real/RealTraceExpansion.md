# A simultaneous expansion of a trace class operator

For a trace class operator $T$ on a complex Hilbert space, `TraceExpansion` supplies a countable family $(x_i,z_i)$ with $\sum_i\lVert z_i\rVert\lVert x_i\rVert<\infty$ such that

$$
\operatorname{tr}(CT)=\sum_i\langle z_i,Cx_i\rangle,
\qquad \langle a,Tb\rangle=\sum_i\langle a,x_i\rangle\langle z_i,b\rangle
$$

for every bounded operator $C$ and vectors $a,b$. The same family in both formulas allows one to expand the trace and the vector pairing in a conjugation integral.

Factor $T=XY$ through two Hilbert–Schmidt operators as in `OperatorTraceStrongContinuity`. In an arbitrary Hilbert basis $(e_i)$ take $x_i=Xe_i$ and $z_i=Y^*e_i$. Both squared norm sums converge, which gives summability of the products. Restrict to the countable support of these products. Both formulas are unchanged because every discarded term contains a zero vector. The first formula uses cyclicity for the Hilbert–Schmidt pair $CX,Y$ and the basis trace formula. The second follows by expanding the inner product of $X^*a$ and $Yb$ in the same basis. Separability of the Hilbert space is unnecessary.
