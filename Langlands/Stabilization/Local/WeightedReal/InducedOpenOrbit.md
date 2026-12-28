# The induced set from open intersections and the orbital limit

`InducedOpenOrbitStatement` relates the two descriptions on p. 255 of Arthur, *The local behaviour of weighted orbital integrals*, immediately before and in (6.6). It gives a version for the real twisted chart with origin $z$. Write $B_g(y)=g^{-1}y\theta(g)$ and $C(y)=\{B_g(y)\}$. For a Levi point $p$ and real parabolic $P$ use the radical coordinates
$$
S(u)=j(p)i(u)z,\qquad A(y)=\{u\mid S(u)\in C(y)\}.
$$
Here $i$ is the radical embedding. Stability of the radical under the origin action is built into `RealParabolic`, so the coordinates correspond to multiplying the twisted point by the radical. The intersection condition in the statement means nonempty and open in these coordinates.

Assume the nonzero restricted root weight spaces for the split action span the Lie algebra of the radical. Use compatible measures on the Levi centralizer quotient, assume its orbital image is finite on compact sets, and assume the specified product decomposition of the ambient Haar measure in Levi, radical and compact coordinates.

Then there is a unique regular measure giving the unweighted discriminant-normalized limit against real compactly supported continuous functions along `regularApproach`. The quotient integrands are eventually integrable for each test. This measure is nonzero and invariant under twisted conjugation. A class has nonzero measure exactly when $A(y)$ is nonempty and open. These classes admit a finite list of representatives $S(v_l)$ and their union has full measure. A measurable set is null exactly when its inverse image under each map $g\mapsto B_g(S(v_l))$ is Haar null.

In particular, two parabolics satisfying the hypotheses with the same `RealJData`, point and ambient and centralizer measures give the same classes. The limiting condition specifying the measure uses none of the parabolic choices. The statement concerns the invariant measure class used in Corollary 6.2. Absolute continuity of a weighted distribution requires a further argument.
