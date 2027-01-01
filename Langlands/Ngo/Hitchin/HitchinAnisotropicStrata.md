# The anisotropic open from the geometric component quotients

`HitchinAnisotropicStrataStatement` states a form of the opening assertion
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §6.1, p. 104,
using §5.4.7, p. 97, and the geometric content of §§5.5.1–4, pp. 98–99.
It separates the finiteness test for individual component groups from the
comparison of the étale sheaf with arbitrary families of torsors. This
module states the result.

## Geometric setting

Start over a field with a smooth proper geometrically connected curve, a
coefficient scheme over the curve, a regular open therein and a scheme
representing the functor of sections. The representing scheme is
quasi-compact and locally of finite type over the field. The commutative
group $J_0$ on the coefficient scheme is smooth affine with geometrically
connected fibres on the regular open. A smooth $J'_0$ maps to it as the
relative identity component. Use the universal section and the base where
it is generically regular.

Take an integral surjective extension to an algebraically closed field.
The curve after base change is assumed projective, smooth of relative
dimension one and geometrically connected. Use the base changes of the
section scheme, coefficient scheme, regular open, groups and inclusion.
The toral cover is finite flat surjective and étale over the regular open.
It carries the invariant action of a finite étale group, simply transitive
there. A finite étale surjective frame cover splits the deck data with
finite groups $W,D$ and $|W|$ invertible. Use a root datum with finite
free cocharacter lattice $N$, a regular torus chart, an action of
$W\rtimes D$ on $N$ and the subgroups $W_0(\kappa)$ for characters with
values in an algebraically closed field of characteristic zero.

The component input is `SplitPicardFormulas` for every compatible neutral
chart. It concerns geometric curves with a regular mark, toral lift and
frame. It gives the two surjections from $N$, their dual images for the
inertia and stabilizer pair of the normalized split cover, and their
values on modifications. There is no relative rigidified representation
hypothesis. No lower bound on a divisor degree is needed for this
implication, which does not assert irreducibility of a pointed base.

## Conclusions

There is a unique open of the original generically regular base whose
geometric points have finite Picard component group. The comparison with
the changed regular base is Cartesian, integral and surjective. One
universal cameral normalization works for all rational marks on the
changed curve. For each mark one obtains a lift to the frame cover, a
radicial stratification for the pointed normalization and the geometric
inertia and stabilizer labels of `IsPointedMonodromy`. The inverse image
of the open on this pointed space consists of precisely the strata with
$N^{W_{\tilde a}}=0$. The neutral quotient stalk is also compared to the
neutral component set on the original test curve by `NeutralStalkComparison`.

`GeometricPicardQuotients` gives both quotient descriptions on that
pointed space and the unique epimorphism between the quotient sheaves
preserving the cocharacter projections. The neutral relations give
coinvariants and the full relations use the inertia condition on dual
characters. For either group `GeometricPicardQuotient` includes the
variation in `ComponentQuotientOnStrata`, in particular constant
quotients on fixed-label restrictions and finite stalks on the
invariant-free locus. It gives surjections onto the actual geometric
Picard component groups with exactly those kernels. Each cocharacter is
realized by a global torsor whose values on all étale tests are that
label.

The first `Realizes` identifies the quotient stalks additively with the
geometric groups, matching germs of cocharacters, and identifies sections
with assignments étale locally given by cocharacters. For assignments
étale locally given by arbitrary torsor families, the second `Realizes`
is conditional on `OpenEquality` for these families. That condition says
that component equality for each pair on a test is detected by an open of
the test. The unconditional finiteness criterion uses the first comparison
alone. `HitchinPicardStrataStatement` treats the full comparison and the
extension morphism on the regular base under relative representability
hypotheses.
