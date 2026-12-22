# Changing lattices in a coroot denominator

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.3.6–7, pp. 965–968, compare spectra for two affine height lattices.
The periods of the stable parameters can differ from the ordinary periods.
`LatticeDescent.LatticeDescentStatement` isolates an algebraic argument for the
passage to rational functions on the ordinary torus in that comparison. Work
in common linear coordinates after fixing origins.

Write $\Gamma$ for the source lattice and $\Lambda$ for the target. Assume
$\Lambda$ is full and every $x\in\Gamma$ has a positive multiple in $\Lambda$.
This last condition holds for commensurable lattices. Let $f$ on the complex
torus of $\Gamma$ be rational with a list $L$ of binomial factors with exponents
on the given coroot rays, in the sense of VIII.1.8(2). The statement supplies
an enlarged denominator $K$ on $\Lambda$ with exponents on the same allowed rays.
On the common parameter space, nonvanishing of $K$ implies nonvanishing of $L$.
Every deep shift for $K$ with a given direction is deep for $L$ in that direction.

For a period $\mu$ of $\Lambda$ and $c\ne 1$, `Step` specifies the operation

$$
  F(\lambda)\longmapsto
  \frac{F(\lambda+i\mu)-c F(\lambda)}{1-c}.
$$

The conclusion gives a finite sequence of these operations, `project`, for which
the resulting lift of $f$ multiplied by the new denominator is the lift of a
regular function on the target torus wherever $K$ is nonzero. Such operations
fix periodic functions, so the conclusion applies in particular to the
periodic imaginary restriction appearing in VIII.3.6. For an arbitrary input
the rational identity concerns the projected lift. The statement makes no
claim that the original function is periodic or that its values at poles are
determined by the rational identity.
