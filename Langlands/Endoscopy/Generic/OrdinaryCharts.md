# Ordinary Weyl integrals from the geometry of the charts

`OrdinaryChartsStatement` is a sufficient criterion for the integral
identities in `WeylRows.Disintegration`. This is a derived step in the
Lie algebra Fourier comparison used for AGIKMS, *Local Intertwining
Relations and Co-tempered A-packets of Classical Groups*, Appendix D.3,
pp. 184–185.

Work over a nonarchimedean local field of characteristic zero with affine
group schemes \(G,H\) locally of finite type. Use a field extension \(K\)
for the geometric orbits. Fix ordinary data \(D\), two Lie kernels \(P,Q\)
for the same character satisfying `IsKernel`, Cartan systems \(C,E\), and
a common measured topological parameter space with measurable open sets.
A map \(p\) assigns each parameter a target element \(y\) and rational
transversals of its source image and its stable class. Assume that \(y\)
varies continuously.

`WeylRows.OrdinaryAtlas` specifies the following conditions on two finite
systems of measured Cartan branches for the self-dual Cartan measures.
The parameters distinguish stable classes. On its pieces each branch
has mutually inverse lift and parameter maps (`CartanBranch.Inverts`).
On the source the points of a branch are related to its target parameter
and have weight \(\Delta(y,x)\). Above each regular source point there
is exactly one branch for each related stable class. A target point on a
branch belongs to the corresponding stable class and has weight one.
Each target Cartan point in a represented class belongs to exactly one
branch, and almost every target Cartan point is in a represented class.

Assume compact cutoffs for the two systems of rows and bounded normalized
orbital integrals for each test on each regular Cartan. For any target
row, its source image and its full stable class must consist of regular
points. At related pairs the factor must be invariant under rational
conjugation of the source point and stable conjugation of the target point.

Then for **every** system of reverse transversals, the two weighted Weyl
sums give integrals of the ordinary row values over the common parameter
space, with integrable integrands, for every `RegularWeight`. The source
sum uses the reverse average over rational classes, and the target sum
uses the weight itself. Existence of the measured branches remains a
geometric hypothesis.
