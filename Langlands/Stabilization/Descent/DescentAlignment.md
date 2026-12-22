# The real map in the comparison of descent factors

`DescentAlignmentStatement` gives the real linear algebra of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VI.6.10, printed pp. 722–724, especially (7)–(9) and (11).

Work in a finite-dimensional real inner product space $E$. For the application
$E$ is the direct sum of the split components of the smallest local Levi
subgroups on p. 720. Let $M,R,L$ represent the sums for the initial Levi,
the intermediate family in the auxiliary sum and the family fixed in (3).
Let $A,G$ represent the diagonal images of the global Levi and ambient
split components. Assume $G\le A\le M$, $R\le M$ and $G\le R\cap L$.

Using orthogonal representatives for quotients, `descentPair` is the map

$$D\colon A\cap G^\perp\to (M\cap R^\perp)\times L^\perp,\qquad
 x\mapsto (\operatorname{pr}_{M\cap R^\perp}x,\operatorname{pr}_{L^\perp}x).$$

It is bijective exactly when

$$ A\cap(R\cap L)=G,\qquad A+(R\cap L)=M,\qquad R+L=E.$$

For any proposed common upper Levi space $G\le Z\le R\cap L$, the two
conditions `DescentComplementary G M A Z` and `DescentComplementary Z ⊤ R L`
hold together exactly when $D$ is bijective and $Z=R\cap L$. These are
(7) and (8), with (8) on the direct sum of the local spaces. In particular
there is at most one subspace contributing to both stable descent factors.
The statement concerns split components. It leaves the realization by a
Levi, ellipticity of the data and the measure comparison (10) separate.
