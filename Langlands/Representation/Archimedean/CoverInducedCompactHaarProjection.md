# Orthogonal projection in the minimal smooth compact picture

Let \(V\) be the minimal smooth compact picture on a finite central cover,
with isometric inducing data on a complex Hilbert space. For normalized Haar
measure on the lifted compact subgroup \(\widetilde K\), write \(j\) for the
map from \(V\) into the Haar \(L^2\) realization. For a closed
\(\widetilde K\)-invariant complex subspace \(S\) of \(V\),
`inducedFamilyCompactHaarRetraction` constructs a continuous complex-linear
map \(r:V\to S\) with \(r|_S=\mathrm{id}_S\). Its image under \(j\) is the
orthogonal projection of \(j(v)\) onto \(\overline{j(S)}\).

Equivariance of \(j\) gives left-invariance of \(\overline{j(S)}\).
The left regular action is unitary, so its operators commute with the
orthogonal projection. The smooth representative theorem of
`CoverCompactL2SmoothMap` therefore applies to the projection of \(j(v)\).
The projected Haar class satisfies right Levi covariance because
\(\overline{j(S)}\) lies in the closed covariance subspace. Minimal compact
extension realizes the smooth representative in \(V\).
`frechetClosedGraphLift` makes the lift continuous in the compact-picture
topology. The intersection theorem of `CoverInducedCompactHaarSubspace`
puts its values in \(S\). Injectivity of \(j\) carries the identity of the
orthogonal projection on \(\overline{j(S)}\) back to \(S\).
Injectivity also transfers commutation with the left regular action to
the corresponding commutation of the smooth retraction with the compact
action.
