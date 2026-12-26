# Differentiating a specialized affine family

To interpret the polynomial jet test on a chart, one needs to pass from polynomials with parameter variables to the actual polynomial on the chart. For an affine family $A$ over $K$ and a parameter tuple $Y$ over $K$, `specialize` sets

$$
F_i=A_{i,0}+\sum_j A_{i,j}Y_j,
$$

where the first term denotes the base and the sum uses the column coefficients. The parameters are constant along the vector field $v$ on the chart.

The operation $D_v p=\sum_j (\partial_j p)v_j$ is additive and obeys the product rule by expansion. `along_specialize` applies these derivative formulas to the affine expression and uses that each constant has zero derivative. For a polynomial $f$ over a subfield of $K$, `along_aeval` proves

$$
D_v(f(F))=\sum_i (\partial_i f)(F)D_v(F_i)
$$

by induction using constants, addition and multiplication by a variable. In the last case exactly one derivative of the new variable contributes.

Now evaluate over an extension field in a compatible tower. `eval_value` uses composition of polynomial evaluations and `eval_specialize` to identify the value of the polynomial family at the chart point and the image of $Y$ with that of $f(F)$. Applying this also to the partial derivatives of $f$ proves `eval_direction`, which identifies the direction from the polynomial jet with the value of $D_v(f(F))$.
