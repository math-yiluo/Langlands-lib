# The simply connected covers in VII.8.3

`DescentCoverStatement` is the substitution leading to VII.8.3(1) in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
pp. 918–919. The starting equality is the reordering in VII.8.1(1), with
the two common prefactors suppressed as in `DescentAssemblyStatement`.
Here those prefactors are reinstated using the connected Weyl group at the
torus coordinate and the set of aligned self-transporters `chambers.fix`.

`Family.Cover` uses a parameter system on each connected centralizer and a
marked expansion for each simply connected cover and auxiliary level. Its
`pull` is a linear map on the supplied orbital quotients. The level and
test coordinates for the cover may depend on the auxiliary representative.
The intended choices are the levels and maps of VII.7.1 and VII.4.3.
`Matches` specifies the Weyl identification, ordinary comparison,
stabilization and transfer compatibility for the use of VII.8.2.

The first conclusion evaluates the character average of `X` on a descended
test. The character of the separate adelic element `b` is outside the
average of dual pullbacks. `Comparison` is the input of Proposition VII.4.3
in these coordinates. It sets the averaged linear form equal to the
invariant unipotent coefficient of the connected centralizer times
$\tau'^{-1}$, where $\tau'=\tau/\operatorname{covol}$. This uses the
normalization $\tau'_{\mathrm{sc}}=1$ of VII.8.3.

The second conclusion cancels that factor against the mass and cancels the
connected Weyl order. The rational component index, the character of `b`,
the unipotent evaluation and the overall inverse order of `fix` remain.
One sufficiently large auxiliary set works for every rational representative.

This is conditional on the reordering, the two preceding expansion and
elimination statements, nonvanishing of the centralizer Tamagawa numbers,
and eventual `Matches` and `Comparison`. The geometric realization of the
cover and a proof of Proposition VII.4.3 are separate from this deduction.
