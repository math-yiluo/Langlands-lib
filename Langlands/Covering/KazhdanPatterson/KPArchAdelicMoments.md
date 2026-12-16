# Global integral operators as spectral moments

Fix a `ProductAssembly` $q$, an isometric representation with continuous
orbits, a scaled archimedean power family of scale $c$, and a compact open
finite level $K$. Write $U_j$ for the archimedean operators, $Y$ for the
integrated finite Hecke action, and $P$ for the action of the normalized
indicator of $K$.

`levelAction` is $V_j=P U_j$. The two actions commute since their images
in the adelic group commute. Using $P^2=P$ and the scaled convolution law
gives $V_i V_j=c V_{i+j+1}$. Consequently $V_1$ is trace class if $V_0$
is Hilbert–Schmidt, by `hilbertSchmidtProductTraceClass` and $c>0$.

Suppose $T_{x,j}$ acts by the global integral of a continuous test $k_{x,j}$
multiplied by a fixed complex number $z$. Assume the pullback of $k_{x,j}$
is the product of the archimedean function of index $2j+1$ and a finite
Hecke function $g_x$ invariant on the right by $K$. By `product_integral`,
with $d>0$ the product-to-global Haar ratio, `normalized_product` gives

$$
T_{x,j}=A_x U_{2j+1},\qquad A_x=(z/d)Y(g_x).
$$

Right invariance gives $A_x P=A_x$. Assuming $V_1$ trace class,
`integral_traceClass` factors each $T_{x,j}$ through the trace-class
level operator by `levelOperator_moment`. Under the same assumption,
`integralMoments` takes an invariant Hilbert sum and factorizations
$L_i(x)C_i(j)$ of the compressed traces of $T_{x,j}$. It substitutes the
operator identity into `IsScaledPowerFamily.spectralMoments` to obtain
`HasSpectralMoments` for the global traces with their given normalization.
