# Relative plane signs of an ordinary conjugator

Let $E$ and $B$ be two complexifications of real plane charts on the same quadratic space. Write $z,z'$ for their plane signs. A signed move $p$ acts on plane indices through `planeOrder`, the permutation obtained by transporting its permutation back along `chamberOrder`. Write $p^*z'$ for `planeSigns hn p z'`. The isometry `planeChange` first acts by `chartMove` in the source chart and then aligns the ordered axes by `E.transition B`.

If $t=\operatorname{act}(p,u)$, the resulting map $M$ intertwines $R_E(t)$ with $R_B(u)$. Its determinant is the determinant of the transition times `flips p`. `planeChange_cocycle` computes

$$
 M^{-1}\overline{M}=E.\mathrm{rotate}\bigl(\mathrm{ellipticSigns}(p^*z'/z)\bigr).
$$

In the chart, complex conjugation exchanges the axes and multiplies both by the sign of the plane. The optional exchange in the move commutes with this swap. Applying `descent_relative` therefore gives the indicated ratio. This adapts the calculation of `ComplexChart.transition_lift_cocycle` in `RealEllipticWeylStatement` to all the planes of the ordinary torus.

For a torus correction $a$, `planeChange_real_iff` says that $M E.\mathrm{rotate}(a)$ extends a real isometry precisely if $p^*z'=z$ and $a$ lies in the image of the circle torus. Indeed, `real_iff_of_sign_cocycle` uses `extendsReal_iff` and uniqueness of the cocycle to force the sign vector to equal $a/\sigma(a)$. Each entry of the latter is positive by `boundary_pos`, so all signs are positive, and `sigma_fixed_iff` gives the compact correction. Conversely these conditions make the cocycle trivial. The argument generalizes `ComplexChart.lift_real_iff` to any isometry with a sign cocycle.

`soConjugate_iff_planeChange` allows distinct orientations of the two charts. With nonzero source denominator, a complex special orthogonal conjugator exists precisely when some matching move gives a determinant-one plane change. To see necessity, undo the chart transition and apply `move_of_rotation`. If all coordinates differ from their inverses, comparison with the given conjugator reduces the determinant calculation to `rotation_centralizer_det`. Otherwise a self-inverse coordinate allows changing the sign of the determinant with `act_toggle_of_inv` and `flips_toggle`. Consequently `soConjugate_with_cocycle` gives a special conjugator with toral sign cocycle. The descent test concerns this explicit plane change and its torus corrections.
