# Descent of invariant unramified characters

This gives a sufficient criterion for a generator-invariant unramified character to be a pullback along the norm in the spherical trace comparison of Labesse (1990, Proposition 9, pp. 526–528).

`HasCyclicValuations σ K I` means that integer valuations indexed by $I$ give a surjection onto $\mathbb Z^I$, with kernel $K$, and that precomposing any coordinate by $\sigma$ again gives one of the coordinates.

## Kernel of the norm modulo the level

Take $d>0$ and $x$ with ordered norm of length $d$ in $K$. Write $F_i(k)$ for the $i$-th valuation of the length-$k$ partial product. Thus $F_i(d)=F_i(0)=0$. If precomposition by $\sigma$ takes coordinate $i$ to $j$, the ordered product formula gives

$$
F_j(k)=F_i(k+1)-v_i(x).
$$

Choose $y$ with $v_i(y)=\max_{0\leq k<d}F_i(k)$. The shift replaces $F_i(0)$ by the equal value $F_i(d)$, so $v_i(\sigma y)=v_i(y)-v_i(x)$. This proves `HasCyclicValuations.exists_twisted_mem`, namely $y^{-1}x\sigma(y)\in K$.

## Descent

For a norm comparison, assume that elements mapping to the base torus level have ordered norm in the upper level. By the preceding result any invariant unramified character kills the kernel of the composite of the norm with the base valuation. It factors through the image by lifting along a right inverse. `Langlands.Topology.exists_complex_character_extension` extends this character from the image to the full base lattice. Composing with the valuation gives the unramified character in `NormComparison.exists_pullback_of_invariant`.

`UnramifiedSimilitudeDatum.exists_pullback_of_cyclicValuations` verifies the compatibility of the ordered and descended norms with levels by scalar extension, leaving the upper coordinate condition as a hypothesis. The norm also contains every degree power, by taking the norm of the scalar extension of the base point. Therefore equality of absolute values after pullback implies equality of absolute values on the base, by injectivity of the positive degree power on nonnegative real numbers.
