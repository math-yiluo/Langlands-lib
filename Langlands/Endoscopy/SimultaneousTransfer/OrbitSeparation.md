# Detecting rational classes by relative transfer factors

Consider the regular inversion problem of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.4.9,
pp. 91–92, over a characteristic zero nonarchimedean local field. Fix a
strongly regular $p$, a maximal torus $T$ containing its full centralizer
$Z$, and a nonempty set $U$ of rows through $p$. For a row $b$ the
function `RowAt.relativeFactor` is

$$D_b(q)=\Delta_b(q)\Delta_b(p)^{-1}.$$

Here the factors are extended by zero away from matching points. On the
rational points of the geometric orbit of $p$ the factors are units,
since the whole orbit matches. `Shift.relative_ne_iff` uses the relative
factor formula to cancel $D_b(q)$ in $D_r(q)=vD_b(q)$. The value changes
exactly when $v\ne 1$.

`RowSet.OrbitSeparation` tests the rational $q$ in the
[geometric torus orbit](TorusConjugators.md) of $p$ that are outside its
rational twisted conjugacy class. For each such $q$, one character of
$H^1(F,Z)$ must act by [shifts](RowSeparation.md) from every $b\in U$
to some $r\in U$ changing $D_b(q)$. The same character works for all
starting rows at this $q$. The condition permits different characters
for different $q$.

`kernelSeparation_iff` proves equivalence to separation of the nontrivial
classes killed in $H^1(F,T)$. A point as in the test represents such a
class, so a separating character changes the relative value from each
starting row. Conversely every such class has a representative in the
torus orbit. It is strongly regular because it matches any chosen row in
$U$. A shift changing the relative value there detects that class.

By local torus duality, separation on all of $H^1(F,Z)$ supplies the
shifts pulled back from the fixed dual points of $T$. Combining this
with the kernel criterion proves `fullVariation_iff_orbit`. Full variation
is equivalent to the existence of a set of rows supporting those torus
shifts and satisfying the pointwise test. When such sets and tori exist
at every essential point, `characters_of_orbits` and `blocks_of_orbits`
give the character rows and regular inversion blocks. These implications
do not establish that the given endoscopic data supply the shifts.
