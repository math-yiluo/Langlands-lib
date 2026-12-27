# Comparing the proper restrictions in different charts

These definitions isolate the use of Mœglin–Waldspurger, volume 1, II.1.6 and II.1.7(1), pp. 197–198, in the passage to II.1.7(2)–(3), p. 198.

`PointHeight` is the multiplier law on compact representatives of an invariant row at a specified point and geometric input. Its height is that of the image of the point in the ambient twisted space. The weight on a test cut by $b$ is multiplied by the value of $b$ at that height.

`RespectsComponents` concerns a linear comparison $e$ from almost compact classes in one chart to those in another. For each output height $y'$ some input height $y$ suffices to determine that component, meaning

$$ \ker(\operatorname{component}_y)\subseteq
\ker(\operatorname{component}_{y'}\circ e). $$

This allows a change of height coordinates. It ensures that pulling back an almost compact functional depending on finitely many components again gives such a functional.

`PerturbedRows.Restrictions` asks that the original lower forms be the almost compact extensions of the base rows. For each proper index $j$ in a perturbed ambient recursion, take its corresponding original index $k$. There must be a comparison $e$ as above carrying the original spectral map at $k$ to the perturbed spectral map at $j$. The pullback of the lower form at $j$ must restrict on compact classes to the branch row at $k$, for every geometric input. These identities concern fixed linear maps, independently of the perturbation parameter.
