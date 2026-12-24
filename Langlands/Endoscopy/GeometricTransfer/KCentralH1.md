# Real rational orbits in centralizer cohomology

This is a cohomological description of the indexing of rational orbits over the real K-space in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.9, p. 92. It uses the projected simply connected classes that specify the components in I.1.11.

For a point $p$ in component $i$ with a `SemisimpleModel`, write $Z$ for its full centralizer, $G=G_i$ and $G_{\rm sc}$ for the simply connected cover of the derived group. Then `rationalClassEquiv` identifies the rational conjugacy classes in the geometric orbit of $p$ across the K-space with

$$\{a\in H^1(\mathbb R,Z):\ i_*(a)\in\operatorname{im}(H^1(\mathbb R,G_{\rm sc})\longrightarrow H^1(\mathbb R,G))\},$$

where $i_*$ is induced by the centralizer inclusion. This set is `classFiber`. The cohomology uses `LocalDuality.SchemeH1` with locally constant cocycles over an algebraic closure. The result uses pointed sets, with no commutativity or connectedness assumption on $Z$ beyond the given semisimple model.

## Proof

The equation for the full centralizer is the fixed point equation for the twisted adjoint action. By representability, any geometric element satisfying it lifts uniquely through the centralizer inclusion. Apply this pointwise to a `CentralCocycle` of `KCocycle`. Injectivity of the inclusion proves the crossed homomorphism law upstairs, and the Galois group is discrete. The lift to the simply connected image then places `toH1` in `classFiber`.

Two such cocycles give the same cohomology class precisely when they are equivalent in `KOrbitClasses`. In one direction, project the coboundary through the inclusion. For the converse, lift the centralizing element through the representing map and use injectivity again. For surjectivity take representatives of the given class and its simply connected lift. Equality of their ambient cohomology classes provides the coboundary required in `CentralCocycle.lifts`. Project the centralizer representative and lift back to recover the original representative by uniqueness. This gives `classEquiv`. Its composition with `orbitEquiv` proves the asserted classification.
