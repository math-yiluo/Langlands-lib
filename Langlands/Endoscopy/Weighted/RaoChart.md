# Compact coordinates for the unipotent integral

Arthur, *The local behaviour of weighted orbital integrals*, §5,
pp. 245–247, uses an open set in a vector space and a square root
density for the unipotent measure. In §6, pp. 250–253, a further
variable runs over the unipotent radical. `RaoChartStatement` concerns
the support and continuity issues in using these variables for the
central shifts of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5, pp. 194–195. It is a derived statement.
The file defines the resulting `DensityData` given a `Box`. It does
not prove existence of the box or the orbital measure formula.

## Parametrization

Fix a `RadicalOrbit` over a nonarchimedean local field $F$, with
the topological group law on $G(F)$. Write $N$ for the radical.
`RaoData` uses three finite sets of coordinates, giving vector spaces
$X=F^\alpha$, $Z=F^\beta$ and $V=F^J$. On $X$ use
$$d\nu(x)=1_O(x)\sqrt{|P(x)|_F}\,dx$$
with the residue normalized absolute value. As in
`RaoSectionDataStatement`, $O$ is open and $P$ is nonzero somewhere on
$O$. In positive dimension $O$ is stable under some expanding scalar
and $Z$ has positive dimension. In dimension zero $Z$ is a point and
its Haar mass equals the value of the density. The measurable
equivalence $e:(X\times Z)\times N\to V$ is continuous in both
directions and sends $(dx\times\tau)\times du$ to $dz$. Here $du$ is
sigma finite Haar measure on $N$ and $dx,\tau,dz$ are additive Haar
measures on the respective vector spaces.

The Levi parameter $\xi$ satisfies `RadicalOrbit.Compatible` on $O$.
The map $(x,n)\mapsto\xi(x)n$ on **all** of $X\times N$ is a closed
embedding. The shift $b\mapsto a(b)$ in $G(F)$ is continuous at one.
The compact parameter space $Y$ has measurable opens and a finite
measure. The function $h$ on $Y\times G(F)$ is locally constant
and compactly supported. A bounded measurable factor $\kappa$ on
$X$ can carry the twisting character. In `Box.data` the test is
$\kappa(x)h(y,g)$, while `RaoData.u` is
$$u(b,y,e((x,z),n))=h(y,a(b)\xi(x)n).$$
In particular no local constancy is required of $\kappa$.

## Compact sets

Given compact $T_0\subseteq X$ and $L_0\subseteq N$ the statement
asserts existence of a `Box` with compact $T\supseteq T_0$ and
$L\supseteq L_0$. For all $b$ near one, nonvanishing of
$h(y,a(b)\xi(x)n)$ implies $(x,n)\in T\times L$ uniformly in $y$.
One can take a compact neighborhood of one in the shift torus.
The homomorphism to $G(F)$ is continuous by continuity at one.
Multiply the inverse of its compact image by the projection of the
support of $h$ to $G(F)$, take the compact preimage under the closed
embedding, and enlarge the two projections by $T_0,L_0$.

`RaoSectionDataStatement` supplies the measure facts in `Box`,
including concentration on $O$, equality of the total masses of
$\nu$ and $dx\times\tau$, and a compact $K\subseteq Z$ with enough
volume to dominate the density on $T$. Either all singletons have
zero $\tau$-measure or the density equals $\tau(K)$ throughout $T$.
Take a nonempty compact $W$ containing $e((T\times K)\times L)$,
for example by adjoining zero to this image. The asserted constancy
of $u$ near each $(1,y,w)$ follows by continuity of the argument of
$h$. The indicator identity in `Box.data` then uses the pointwise
support condition outside $W$ and cancellation of $e$ with its inverse
inside $W$. This retains all measures and the original coordinate
map for evaluating functions on the reference parabolic.
