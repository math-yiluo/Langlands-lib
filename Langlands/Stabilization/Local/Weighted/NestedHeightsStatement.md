# One compact component for all nearby perturbations

`NestedHeightsLaws` derives the fixed component comparison used in the power estimate of Mœglin–Waldspurger, volume 1, II.1.7(2)–(3), p. 198, from the compact height law II.1.7(1) and the extension in II.1.6, pp. 197–198.

First let $V$ be a functional on almost compact classes depending on finitely many components, with compact restriction $I(d)$. If this compact row satisfies `PointHeight` at $p$, then for every almost compact class $x$,

$$ V(x)= I(d)(\operatorname{component}_{H(p)}x), $$

where the height is taken after embedding the point in the ambient space.

Next fix a system `PerturbedRows`. On a whole neighborhood of $1$ the height in $Y_k$ of $\operatorname{cen}(t)p$ embedded through $Z_l$ equals the height of $p$ embedded directly into $Y_k$, simultaneously for all incident pairs $(l,k)$. This assertion holds before restricting to general position.

Finally assume `Restrictions`, the compact height laws for the base rows, the eventual compact height laws for the branch rows at the translated points and the eventual identification of the ambient noninvariant integrals with `perturbedJ` on each test. Then `PerturbedRows.Compatible` holds. In particular the proper terms can all use the original height components. Identification of the spectral and compact maps between charts and the noninvariant normalization remain inputs.
