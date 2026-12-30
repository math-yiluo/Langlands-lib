# Haar volume in the radical chart and the full-fixer Jacobian

`Facet.fixerChartVolume` proves the volume comparison in
`FixerChartVolumeStatement`. `Facet.fixerJacobian` deduces
`FixerJacobianStatement` by `fixerJacobian_of_chartVolume`. The comparison
uses a second set of coordinates built from the adjoint action on coroot
tangents. Its purpose is to detect membership in the full fixer and to
preserve the additive measure in homogeneous coordinates.

## Rational coordinates

Choose positive homogeneous polynomial coordinates on the dynamic
unipotent subgroup by `exists_coordinates`. Write $b(x)$ for the point
with coordinates $x\in F^n$, viewed in $G(F)$, and let $\ell$ be the
linear chart from $F^n$ onto $\mathfrak u$. The auxiliary map $\Phi$ is
determined by the equality over $K=F^{\mathrm{sep}}$
\[
 \ell\Phi(x)=\frac12\sum_{a\in R}\pi_a
  \left(\operatorname{Ad}(b(x)^{-1})H_a-H_a\right).
\]
Here $H_a$ denotes the coroot tangent and $\pi_a$ the projection to the
root line. `fixed_vector` and Galois descent give a rational vector on
the right. By `vector_mem` and `spread_iff` it belongs to the rational
radical, giving `exists_map`.

For continuity choose an $F$-linear retraction from $K$ onto $F$ and
contract the displayed equality. For a rational Levi vector in place
of $H_a$, displacement is expressed by `commVector`, continuous in
$x$ by `continuous_commVector`. Extension, a fixed geometric linear
endomorphism and contraction together give an $F$-linear map of
rational vector spaces. This proves continuity after those operations.
`continuous_contracted` extends the result to the span of the Levi
algebra by absorbing each scalar into the endomorphism. Applying this
with the scaled projections, summing and composing with $\ell^{-1}$
proves continuity of $\Phi$ using only topologies on rational spaces.

## Comparing the normalizations

For the subspaces $W_i$ of vectors supported in degrees greater than $i$,
`vector_step` and `spread_iff` give
\[
 \Phi(x+z)-\Phi(x)-z\in W_{i+1}\qquad(z\in W_i).
\]
The degrees are positive and finite in number, so this descending
filtration starts at $F^n$ and ends at zero. `unipotentBijection` with
linear part the identity gives $\Phi_*\mu=\mu$ for every additive Haar
measure $\mu$ on $F^n$.

Characters restrict trivially to the unipotent group, hence the valuation
height vanishes. The displacement of each toral vector has positive
support, and the fixer is a subgroup, so `bound_vector_iff` applies to
$b(x)^{-1}$ and tests membership of $b(x)$ itself. The coordinate
comparison `Chart.Coordinates.splitBound_iff` gives
\[
 b(x)\in K_v\quad\Longleftrightarrow\quad
 \ell\Phi(x)\in L,\qquad L=\mathfrak u\cap\mathfrak g_{v,0}.
\]
The lattice is open by `latticeTopology`. For $\mu=(\ell^{-1})_*dN$,
the measure of the original chart image of the fixer is therefore
$\mu(\Phi^{-1}(\ell^{-1}L))=\mu(\ell^{-1}L)=dN(L)$.

## Displacement of the regular element

The reduction in `FacetFixerJacobianReduction` now applies. Regularity
of $l(z)$ supplies the maximal torus centralizer. For
$Z=l(\operatorname{Ad}(m^{-1})z)$, `lintegral_displacement_eq` uses the
chart volume just computed to obtain
\[
 \int_{U(F)}\varphi(\operatorname{Ad}(u(b)^{-1})Z-Z)\,du
 =\frac{\Delta^L(z)^{1/2}}{\Delta^G(l(z))^{1/2}}
   \int_{\mathfrak u}\varphi(n)\,dN
\]
for measurable nonnegative extended-real-valued $\varphi$, with the
normalizations and residue-normalized discriminant factors of
`FacetFixerJacobian`. The identity linear part above concerns the auxiliary
map $\Phi$. The discriminant ratio comes from the actual displacement of
$Z$.
