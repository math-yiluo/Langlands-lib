# Galois descent in a real K-space chart

The indexing set in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.9, p. 92, uses rational conjugacy classes from all components of the real K-space. To compare these classes, fix a component $i$ and use the frame of I.1.11 to express rational points of each component $j$ in the geometric chart at $i$.

Write $u_\sigma$ for the projection to $G_i$ of the frame cocycle $u_{ij}(\sigma)$. The group isomorphism `change` transports group elements. The space isomorphism `chart` additionally multiplies on the right by the image of the origin. The formula `chart_act` says that these two maps intertwine twisted conjugation. It follows by moving the right factor past the image of the twisting automorphism using `SpaceMaps.intertwine`.

The two images on real points are determined by different equations.

* `changePoint_gal` and `descend_group` characterize the image of `changePoint` by $z = u_\sigma \sigma(z) u_\sigma^{-1}$ for every $\sigma$.
* `chartPoint_gal` and `descend_space` characterize the image of `chartPoint` by $z = u_\sigma \sigma(z) \theta_i(u_\sigma)^{-1}$ for every $\sigma$.

Both descent assertions include uniqueness. For the first equation, naturality and the inner twist law for the frame give `change_gal`. For the second, `chart_gal` uses the descent identity of the translated origin as well. Pulling back through the appropriate bijection makes the point Galois fixed. `fixed_point` applies descent of scheme points over a finite Galois extension. Finiteness of the algebraic closure over the reals follows by embedding it into the complex numbers. Injectivity of extension of points follows from the effective epimorphism on spectra.

Finally `unique_component` shows that if two projected frame cocycles are cohomologous in $G_i$, the components coincide. The translated origin witnesses fixedness of the projected class under the twist, so uniqueness in the defining enumeration of `MW.KSpace` applies.
