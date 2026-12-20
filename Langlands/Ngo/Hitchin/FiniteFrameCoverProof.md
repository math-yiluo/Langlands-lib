# The connected scheme of frames of the monodromy image

`Langlands.Ngo.EtaleRightTorsor.finiteFrameCover` proves both parts of
[`FiniteFrameCoverStatement`](FiniteFrameCover.md). In Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§5.4 and 5.4.2, p. 95, the image
$\Theta$ of geometric outer monodromy gives a connected finite étale
cover $X_\rho$ with a point over $\infty$. Here the cover represents the
right torsor obtained by reducing the group to that image. The proof works
with discrete groups and schemes in independent universes.

## Representing a finite torsor

Let $\tau$ be a right torsor for a finite group $D$ on the big étale site
of any scheme $X$. Given a section $a$ over an $X$-scheme $T$,
`Monodromy.coord` sends a section $b$ to the unique locally constant
function $d$ satisfying $a d=b$. The inverse acts on $a$ by $d$.
`FrameCover.coordinates` transports this equivalence to continuous maps
from $T$ into a discrete copy $A$ of $D$ in the scheme universe. This
also handles disconnected test schemes, where the function can take
different values on different components.

Each section type is small. An empty type is small, and a nonempty one
admits the equivalence above. `FrameCover.shrink_sheaf` transports the
sheaf condition along the objectwise shrinking equivalences. On each
member of a trivializing étale cover, pull its chosen section back to
every test scheme over that member. By `Monodromy.coord_map`, restriction
of sections precomposes their coordinates with the underlying map of
spaces. This gives `FrameCover.localIso` for the shrunk sheaf.

`FrameCover.represent` now applies `finiteLocallyConstantRepresentable`.
The identity of the representing finite étale $X$-scheme $P$ gives a
section $s$ over $P$ after undoing the shrinking equivalence. Naturality
of the representing bijections identifies them, after the same change of
universe, with $t\mapsto t^*s$ for every test scheme. Each chosen local
section gives a map to $P$ over $X$. Since the trivializing family jointly
covers $X$, the map $P\to X$ is surjective.

## Reduction and connectedness

Now suppose $X$ is connected and locally Noetherian. Write $x$ for the
geometric point, $p$ for the given frame and $\rho$ for its monodromy.
The group $D$ may be infinite. Local constancy on the compact fundamental
group makes $\Theta=\operatorname{im}(\rho)$ finite. The homomorphism
$\bar\rho$ to $\Theta$ is locally constant because the inclusion into
$D$ is injective. The realization clause of
[`monodromy`](../Endoscopy/MonodromyProof.md) gives a pointed
$\Theta$-torsor $(\sigma,q)$ with monodromy $\bar\rho$. The pointed
comparison clause gives the unique change of group along $\Theta\to D$
sending $q$ to $p$, since the composite is $\rho$. These two clauses
apply without normality. Represent $\sigma$ as above. The bijection for
$\operatorname{Spec}\Omega$ gives a lift of $x$ pulling $s$ back to $q$.

To prove connectedness, `FrameCover.connected` takes a finite étale
witness $Y$ for the monodromy, with lift $w$ and section $a$. The section
corresponds to a map $b:Y\to P$ with $b^*s=a$. Put $y=b(w)$. For any
lift $z$ to $P$, the coordinate of $z^*s$ relative to $q$ is constant on
$\operatorname{Spec}\Omega$. Surjectivity gives a loop $\gamma$ whose
image is that value. Naturality of transport (`Monodromy.move`) gives
$$
 (\gamma y)^*s=(\gamma w)^*a=q\,\bar\rho(\gamma)=z^*s.
$$
Injectivity of the representing bijection gives $\gamma y=z$.

The component of $y$ is open and closed and is itself finite étale over
$X$. The lift $y$ factors through it, so naturality for the inclusion
keeps every translate of $y$ in that component (`FrameCover.transport_mem`).
By `Monodromy.meets` every component contains a lift of $x$. Thus the
component of $y$ is all of $P$.
