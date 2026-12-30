# Central twists in the given ambient matrices

Kaletha, arXiv:2209.14357v2, (2.6.1) on p. 32 and §3.2 on p. 52, twists
an ordinary L-group by a cocycle valued in the centre of the dual group.
To use (3.2.1) in a matrix subgroup one wants the ambient L-group in the
same matrices throughout. `AmbientRowStatement` gives a realization of
this construction for a prescribed pinned matrix dual group.

Let $P$ be the split pairing on a torus over a field extension with base
$b$, and let $Y$ denote its cocharacter lattice. Fix a pinned realization
of the dual group in a matrix L-group over a topological group $\Gamma$
with closed points. Give $N,Y,M$ actions of $\Gamma$ and equivariant maps
$N\xrightarrow f Y\xrightarrow g M$ such that a basis of $N$ maps to the
simple coroots, $g$ is surjective and $\ker g=\operatorname{im}f$. Assume
a dual splitting whose first coordinate $s$ is continuous and induces
the prescribed action on the dual torus.

Then the matrix extension `matrixRow` has unique `DualExtension` data
with splitting $w\mapsto(s(w),w)$ and centre parametrized by composition
of characters of $M$ with $g$, followed by the pinned torus embedding.
This includes topological exactness and the action on the centre. For
every central two-cocycle `CoveredLGroup.Law` holds, giving the topological
extension, the factor of its section and the comparison isomorphisms for
cochain changes. The uniqueness concerns the data with these prescribed
coordinates. The ordinary splitting and the lattice maps are inputs.
