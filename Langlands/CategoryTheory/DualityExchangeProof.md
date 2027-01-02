# Mates of composites of contravariant functors

`Langlands.CategoryTheory.DualityExchange.compositeMates` proves
`CompositeMatesStatement`. We use the notation of
[DualityExchange](DualityExchange.md), with composition written right to left.

## Passing to the opposite

Let $\eta'$ and $\eta_b$ be the units of $a'$ and $b$. At $X\in M$ the
mate of $\chi$ across $((a')^{\mathrm{op}},b)$ is the composite

$$
 D i'X \xrightarrow{\eta_{b,D i'X}} j s D i'X
 \xrightarrow{j(\chi_{i'X})} j d r' i'X
 \xrightarrow{j d(\eta'_X)} j d X.
$$

The first hypothesis identifies this map with $\theta_X^{-1}$.
To compute the mate of `θ.inv.rightOp` across $(a',b^{\mathrm{op}})$,
Lean moves `χ.hom.rightOp` through the inverse of `mateEquiv`.
After substituting the first hypothesis, the two sides agree componentwise.
Indeed, the inverse mate at $X$ is the opposite of the displayed composite.
The counit of $b^{\mathrm{op}}$ is the opposite of $\eta_b$, the counit
of $(a')^{\mathrm{op}}$ is the opposite of $\eta'$, and taking opposites
reverses the order of composition. This proves the first equality.

## Pasting

`CategoryTheory.mateEquiv_vcomp` takes the horizontal paste of
`θ.inv.rightOp` and `φ.hom` to the vertical paste of their mates.
The first equality and the second hypothesis identify these mates with
`χ.hom.rightOp` and `ψ.inv`. Expanding `TwoSquare.hComp` and
`TwoSquare.vComp` on components removes the associators, whose components
are identities. The horizontal paste at $X\in M$ is

$$
 i e d X \xrightarrow{\phi_{dX}} E j d X
 \xrightarrow{E(\theta_X^{-1})} E D i' X,
$$

and the vertical paste at $Y\in C$ is

$$
 e d r' Y \xrightarrow{e(\chi_Y)} e s D Y
 \xrightarrow{\psi_{DY}^{-1}} r E D Y.
$$

These are exactly the components of `(composite θ φ).hom` and
`(composite χ ψ).inv`. In the second formula contravariance of $e$
turns $\chi_Y:sDY\to dr'Y$ into the arrow from $edr'Y$ to $esDY$.
