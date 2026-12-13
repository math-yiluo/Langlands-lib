# The hyperspecial level and a positive coroot functional

`unramifiedHyperspecialChamber` proves `UnramifiedHyperspecialChamber` for the
given rational Borel and root models. Write \(P=MU\) for the Borel on points,
\(K\) for the level and \(L\) for the valuation lattice.

## Integral projection

Restrict the composite of the torus projection and valuation to the compact
group \(H=P\cap K\). Its kernel is
\[
H\cap U(M\cap K).
\]
Indeed, valuation zero means that the torus factor lies in the torus level,
and the decomposition with unipotent factor on the left recovers that factor
uniquely. The product of the closed subgroup \(U\) and the compact set
\(M\cap K\) is closed. Thus the kernel is closed in \(H\), even though we have
assumed no continuity of the projection.

In `trivial_of_closed_ker`, each nonempty fibre is a translate of the closed
kernel. The countable family of fibres covers the compact group, so Baire's
theorem gives one fibre with nonempty interior. If \(a\) is an interior point,
then for any \(b\) the map \(x\mapsto ab^{-1}x\) carries a neighbourhood of
\(b\) into that fibre. Hence the homomorphism is locally constant and has finite
image by compactness. Here \(L\simeq\mathbb Z^r\) is countable and torsion-free,
so the image is trivial. Applying the valuation kernel identity again proves
`TorusCoordinates.projection_mem_level`.

## Integral Weyl representatives

Lift a Weyl class to \(n\in N_G(M)\). Under the point identification of the
Borel model, conjugation by \(n\) and by \(n^{-1}\) both carry the rational
points of the torus into the torus. The torus is smooth, connected and affine
over the local field, and its inclusion is closed. Thus
`SubgroupFunctor.range_le_of_localField_points` promotes both containments to
containments on all test schemes. Together they give scheme normalization.

Transport the normalizer point through the compatible generic-fibre
isomorphisms of the integral group and torus. The integral Borel pair gives
fibrewise maximality. By [the integral factorization](IntegralWeylFactor.md),
transporting back gives \(n=t x\) with \(t\in M\) and \(x\in K\). Then
\(t^{-1}n\) is in the normalizer and the level. Since torus points commute,
\(t\) belongs to the centralizer of \(M\) and maps to the identity in the
point Weyl quotient. Thus \(t^{-1}n\) represents the original class, proving
`RationalBorelModel.surjective_weylRepresentative`.

## A common positive direction

Finiteness of the relative Weyl group of the maximal split torus transfers to
\(W\) through the root model. Choose a cocharacter defining the Borel. Its
lattice vector \(x\) satisfies \(\alpha_i(x)>0\) for each listed root by the
model's characterization of Borel roots and its pairing identity.

For lattice vectors \(y,z\), form the integer pairing
\[
F(y,z)=\sum_{w\in W}\sum_j \alpha_j(wy)\alpha_j(wz).
\]
Right multiplication permutes \(W\), giving simultaneous Weyl invariance.
For \(c_i=\alpha_i^\vee\), the square sum \(F(c_i,c_i)\) is positive since the
term at \((1,i)\) is \(2^2\). The reflection sends \(c_i\) to \(-c_i\) and
\(x\) to \(x-\alpha_i(x)c_i\). Applying invariance and expanding gives
\[
2F(x,c_i)=\alpha_i(x)F(c_i,c_i)>0.
\]
Consequently \(y\mapsto F(x,y)\), cast to the reals, is additive and strictly
positive on all the specified coroots. This argument needs no nondegeneracy
on the whole lattice. For an empty root list the zero functional suffices.

## Origin

W. Casselman, *The unramified principal series of p-adic groups I. The spherical
function* (1980), §1, printed pp. 391–393, chooses representatives in the
compact subgroup and describes the compact factors of the minimal parabolic.
Section 3, printed pp. 397–399, uses these representatives for intertwining
operators and a strict convergence inequality in rank one (Lemma 3.2 and its
proof). The functional above provides a single direction for all the coroot
inequalities in the valuation coordinates. These arguments derive the three
properties for the supplied models. The source is
`casselman-1980-unramified-principal-series-spherical-function`.
