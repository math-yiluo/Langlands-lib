# Change of variables in the unipotent radical of a smooth model

`Langlands.Endoscopy.Weighted.parahoricRadical` proves
[`ParahoricRadicalStatement`](ParahoricRadical.md). Let $F$ be a nonarchimedean
local field and $G$ a connected reductive group with a smooth integral model and
an integral cocharacter. Denote the generic cocharacter by $\nu$, the associated
Levi by $L$, the unipotent radical by $U$, and the Levi Lie inclusion by $e$.
Suppose the centralizer of $e(z)$ is represented by a maximal torus of $G$.
For $l\in L(F)$ put $Z=e(\operatorname{Ad}(l^{-1})z)$. The map

$$
N(t)=\operatorname{Ad}(t^{-1})Z-Z
$$

is continuous as a map to $\mathfrak g(F)$ and bijects $U(F)$ onto the image
$\mathfrak u$ of its Lie algebra. With the integral subsets of the group and the
Lie algebra each assigned mass one, every measurable nonnegative extended-real
function $\varphi$ on the ambient Lie algebra satisfies

$$
\int_{U(F)} \varphi(N(t))\,du(t)
=\frac{|D_{\mathfrak l}(z)|^{1/2}}{|D_{\mathfrak g}(e(z))|^{1/2}}
  \int_{\mathfrak u}\varphi(X)\,dN(X).
$$

## Determinant on the radical

The Lie images of the Levi and the two opposite radicals are the zero, positive,
and negative weight subspaces for $\nu$, respectively, by the weight computations
in [LeviLatticeActualProof](LeviLatticeActualProof.md). They form a direct sum,
and `leviBracket` gives stability of both radical subspaces. The proof of
`base_factor` applies [RadicalOpposition](RadicalOpposition.md) to $e(z)$.
The nonzero ambient discriminant and the block formula imply that the Levi
discriminant and the radical determinant are both nonzero. The square-root formula
then identifies the inverse absolute value of the radical determinant with the
ratio in the integral.

A rational Levi point centralizes $\nu$. The proof of `map_unipotent` identifies
its rational adjoint action with the action of the corresponding base point.
`IsNormalizingPoint.map_weightSpace` for the identity torus automorphism shows
that this action preserves every cocharacter weight space, hence also their
positive sum. Restricting the conjugating Lie automorphism to this sum gives a
linear equivalence. Equivariance of $e$ and preservation of brackets show that
it conjugates the two restricted adjoint operators. Thus `conjugate_factor`
uses the same determinant and the original ratio for every $l$.

## Coordinates and measure

Smoothness of the given model allows `exists_coordinates` to furnish homogeneous
coordinates of positive weights $d_j$. They give a homeomorphism $E:F^n\to U(F)$
and a continuous linear equivalence $\ell:F^n\to\mathfrak u$. The coordinate
formulas of [UnipotentPushforwardTriangular](UnipotentPushforwardTriangular.md)
put $N(t)$ in $\mathfrak u$ and prove continuity of $\Phi=\ell^{-1}NE$.
For the filtration $W_i$ of vectors whose coordinates of weight at most $i$
vanish, the conjugate $B=\ell^{-1}(\operatorname{ad} Z|_{\mathfrak u})\ell$
preserves $W_i$ and satisfies

$$
\Phi(y+w)-\Phi(y)-Bw\in W_{i+1}\qquad(w\in W_i).
$$

`chart_bijective` uses positivity and the maximum weight to establish the
endpoints of the filtration. Since the determinant of $B$ is nonzero,
`unipotentBijection` gives bijectivity of $\Phi$. Composing with $E^{-1}$ and
$\ell$ proves continuity and bijectivity of the map into the subtype, yielding
the stated continuity and `Set.BijOn` in the ambient space.

Finally left translations in these coordinates satisfy the triangular identity
with linear part the identity. The two integral subsets have identical coordinate
preimages. With these facts and the same formulas for $\Phi$, the proof applies
`lintegral_unipotentPushforward_of_coordinates` from
[UnipotentPushforwardChart](UnipotentPushforwardChart.md). Substitution of the
inverse determinant factor gives the asserted normalization.
