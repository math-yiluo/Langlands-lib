# Ordinary matrix coefficients on one inducing block

`CompactTransfer.OrdinaryMatrixStatement` reduces the ordinary matrix hypothesis in `SliceBlock.HasMatrixType` to coverage by scalar entries. The motivation is Delorme–Mezo, *A twisted invariant Paley–Wiener theorem for real reductive groups*, §8.5 (8.6)–(8.7), pp. 373–374. This concerns realization by tests with a common compact type bound in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4 (2).

Fix a twisted inducing block and a character $\beta$. `SliceBlock.Frames` specifies two fixed irreducible compact actions on the same positive-dimensional coordinate space. At each parameter $x$, the maps $j_x$ (`inp`) and $i_x$ (`out`) intertwine these actions with the ordinary representation. The latter is isometric onto the full specified output isotypic space. On slice $r$, the twisted operator at the chart origin carries $i_x$ to $\beta(r)j_x$.

A matrix family $F$ is realized if a single test of the specified left type satisfies, for every parameter and vector,

$$\int f(g\delta)\,\pi_x(g)j_x(v)\,d\mu(g)=i_x(F(x)v).$$

`Frames.Realizes` includes integrability in the ordinary group chart, with the measure pulled back to the full subgroup. `Frames.entries` is the span of all $x\mapsto\ell(F(x)v)$ from such families.

Suppose the measure is left and right invariant and the tests are stable under left compact translations and all twisted right translations (`Tests.LeftCompactRightGroupStable`). Then for each scalar function $g$ in `entries` and each fixed matrix $T$ the whole family $gT$ is realized. In particular, if `entries` contains every coefficient required by `TwistedSlices.IsCoefficient` for $\beta$, the ordinary matrix condition holds. The scalar coverage assumption is separate from the conclusion about the matrix factor.
