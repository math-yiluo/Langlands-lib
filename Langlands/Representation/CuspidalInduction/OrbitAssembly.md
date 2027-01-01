# Adding compact inductions on all active orbits

Fix a section $i\mapsto x_i$ of the quotient of the evaluated support by $G$. Write $H_i=G_{x_i}$ for the full stabilizer, $W_{x_i}=\operatorname{im}P_{x_i}$ and $W=\sum_{x\in\Lambda}W_x$. For the separated family the map `addOrbits` adds the [induced inclusions](Statement.lean) on the algebraic direct sum. It intertwines by `addOrbits_equivariant`, checked on individual summands.

## Image and coordinates

`orbit_mem` expands an induced inclusion as a finite coset sum. Every term is a translate of a fiber vector, hence lies in $W$. Conversely `translate_in_image` uses the Library induction unit for the smooth fiber, followed by translation. The result maps to the prescribed translated fiber vector by `cosetSum_comp_unitMap`. Since each active point is a translate of its chosen representative, these two facts give `addOrbits_range`.

In the Library convention the function is $F_i$ on $G$ with covariance on the left and action by right translation. The [inversion map](LeftFunctions.lean) gives $f_i(g)=F_i(g^{-1})$, with $f_i(gh)=\pi(h)^{-1}f_i(g)$ for $h\in H_i$, acted on by left translation. The equality of the two inclusion sums is `LeftModel.sum_invert` in [LeftSum](LeftSum.lean). For $C$ the sum of all inclusions, `recover_orbit` gives

$$P_{gx_i} C(F) = \pi(g) f_i(g).$$

On the $i$-summand this is [recover_value](Induction.lean) at $g^{-1}$. A term from another summand is killed by orthogonality (`orbit_vanish`), since an equality of translated points would identify the two quotient classes. Induction on the direct sum gives the general formula. This proves independence of the coset lift as the left hand side only uses the point. It also recovers every $F_i$ by injectivity of inversion, proving `addOrbits_injective`.

## Inverses and choice of section

`orbit_equivalence` restricts the codomain of $C$ to its image $W$. With $B$ the [point equivalence](PointAssembly.md), `decomposes` uses $A=B^{-1}C$. Its inverse takes $a$ to functions with left values $\pi(g^{-1})a_{gx_i}$. The proof applies the forward formula to the actual inverse image in the direct sum. Thus the inverse is linear and equivariant and lies in the sum of `CompactFunctions` by construction. In coordinates only orbits meeting the finite support of $a$ can contribute, and each point of that support in an orbit accounts for one coset. This avoids a choice of a lift at every point. Both source actions are smooth by `smooth_via_generated`.

`change_section` proves that any two sections are related by $C_{r'}^{-1} C_r$. For any $h$ with $x'_i=h x_i$, applying the coordinate formula twice at $gx'_i=ghx_i$ and cancelling $\pi(g)$ gives $f'_i(g)=\pi(h)f_i(gh)$. The map is uniquely determined by commuting with addition since the latter is injective, so it is independent of the transporters and successive changes compose.
