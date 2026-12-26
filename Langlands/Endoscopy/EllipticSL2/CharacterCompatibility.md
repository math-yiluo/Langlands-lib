# Character integrals under a change of quadratic generator

Consider the elliptic norm-one tori of Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75. The following change of coordinates for families of character integrals is derived from this model and the trace criterion of `TraceCompatibility`.

For $d_i=d_j r^2$ with $r$ a unit, `generatorEquiv` is the topological group isomorphism $E$ sending $a+b\eta_i$ to $a+rb\eta_j$. Multiplication and the norm are preserved by the relation on the two radicands. The coordinate formulas for $r$ and $r^{-1}$ give continuity in both directions. `generatorCharacter` sends a character $\theta$ to $\theta\circ E^{-1}$.

Write $V_i$ for the total Haar mass and $A_i=\kappa_i(t_i)L_i$ for the product of the pinning sign and the scalar at index $i$. `GeneratorCompatible` requires

$$
  \frac{c_i(\theta)}{A_i} = \frac{c_j(\theta\circ E^{-1})}{A_j}
$$

for every such change of generator, including changes within one presentation. As in Lean, division by zero gives zero. In applications $A_i$ is nonzero.

For continuous $g_i$ on these compact tori over a proper nontrivially normed field of characteristic zero, suppose continuous characters separate points on each torus. `traceCompatible_iff_generatorCompatible` identifies trace compatibility of the $g_i$ with this relation on $c_i(\theta)=\int g_i\theta\,dt_i$. Each torus may have its own Haar measure.

Indeed, `integral_generatorEquiv` compares the pushforward of $dt_i$ with $dt_j$ by Haar uniqueness. Applying the same comparison to the constant one gives

$$
 V_j\int (g\circ E)\,dt_i=V_i\int g\,dt_j.
$$

For the character integral of $(V_j/A_j)g_j\circ E$ against $\theta$, this gives $V_i c_j(\theta\circ E^{-1})/A_j$. The corresponding expression on the first torus has the same positive factor $V_i$. Cancellation gives the coefficient condition, and `eq_of_characterIntegral_eq` recovers equality of the rescaled functions from all these integrals. Equality on regular points suffices by continuity and density. Finally, each such change preserves trace, and the ratio of the imaginary coordinates of two regular points of equal trace supplies the required unit in the converse direction.
