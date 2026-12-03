# The automorphism-equivariant family of Moy–Prasad isomorphisms

`MoyPrasadEquivariantFamilyStatement` is the family form of
Kaletha–Prasad Theorem 13.5.1(2). Fix a parahoric building datum over
a nonarchimedean local field \(F\). For \(0<r\le s\) in the weakly
induced torus range (alternative (1)) or the integer-shift range
(alternative (2)), there is a family of surjective homomorphisms
\(\varphi_x:P_{x,r}\to\mathfrak g_{x,r}/\mathfrak g_{x,s}\) with
kernels \(P_{x,s}\). Equivariance is not asserted under alternative
(3) alone.

`HasUnramifiedMoyPrasadComparison` requires a witness of type
`UnramifiedMoyPrasadComparison` in the chosen apartment lift for each
\(\varphi_x\). Its fields record the Lie lattice equalities at every
depth, the homomorphism over \(K=F^{\mathrm{ur}}\), its surjectivity and
depth-\(s\) kernel, and its compatibility with \(\varphi_x\).
`IsUnramifiedMoyPrasadCompatible` supplies the depth inclusions and
the square with \(g\mapsto g_K\) and `GenericLie.baseChangeMap`.
The lattice equalities use the base changes of the models supplied
by `MoyPrasadModelStatement`, as in
`MinimalCongruentMoyPrasadUnramifiedIsomorphismStatement`.

For every rational automorphism \(\theta\) and apartment points
with \(\theta[x]=[x']\) in the chart sense of
`P.AutomorphismMapsPoint`, `P.MoyPrasadEquivariantAt` identifies the
two depth groups and lattices under \(\theta\) and \(d\theta\) and
gives the square for the corresponding members of the family.
If \(g\cdot[x]=[x']\) for \(g\in G(F)\), `IsChartIso.smul` gives
the witnesses for \(\operatorname{Int}(g)\) with point action
\(\Phi=g\cdot{}\), \(c=g\) and affine map the identity. Thus the
square supplies the conjugation and adjoint actions on these
quotients for each such \(g\).

The explicit inputs in the integer-shift case are
`MoyPrasadCongruenceExistenceStatement` and
`MoyPrasadCongruenceEquivarianceStatement`. The weakly induced case takes
`UnramifiedMoyPrasadProductExistenceStatement`,
`BaseMoyPrasadProductExistenceStatement` and
`BaseMoyPrasadProductEquivarianceStatement`.
`MoyPrasadUnramifiedLiftTransportStatement` is the geometric premise
used by both base-field equivariance clauses. For either alternative
the specified maps exist at every point, and the corresponding
equivariance statement applies to all of them at once.

Source is Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
§13.5 and Theorem 13.5.1(2) (printed pp. 474–476, PDF pp. 505–507).
The retained book is `kaletha-prasad-2023-bruhat-tits-new-approach`
(SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`).
The 1 November 2024 corrections have no entry for Theorem 13.5.1.
