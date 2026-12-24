# Bochner integrals of vector-valued families

The lemmas in `Langlands.Analysis` justify integrating an orbit in a
family space and then computing a representative of one component.
They are measure-theoretic consequences of Hölder's inequality, Fubini's
theorem and continuity of linear maps.

`coeFn_integral_l2_vector_ae_eq` extends the representative argument of
`L2BochnerRepresentative` to a complete real normed space $E$. Suppose
$A$ is integrable with values in $L^2(X,\mu;E)$ and $f(y,x)$ is an
almost everywhere strongly measurable representative on the product,
representing $A(y)$ for almost every $y$. For $\sigma$-finite $\mu$ and
$s$-finite $\nu$ the representative of $\int A(y)\,d\nu(y)$ equals
$\int f(y,x)\,d\nu(y)$ for almost every $x$.

For each measurable set of finite measure, multiplication by its real
indicator is continuous linear from $L^2$ to $L^1$ by Hölder. Passing this
map and integration through the Bochner integral and applying Fubini gives
the same set integral for both expressions. Local integrability and
equality of these set integrals give almost everywhere equality by
$\sigma$-finiteness.

`coeFn_integral_smul_projection` applies the result after a continuous
linear projection onto an $L^2$ component. Continuity on fixed vectors
and the uniform Lipschitz constant one give joint continuity of the
fibre isometries in the parameters and vector. This supplies measurability
when the vector is itself a representative.

`integral_smul_isometric_orbit` treats an integrable scalar weight. The
orbit norm is constant, so its weighted norm is integrable. A linear
isometry carrying the orbit to another one carries the strong integral
to the corresponding strong integral as well.
