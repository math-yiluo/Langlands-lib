# Existence and uniqueness of the specified product Moy–Prasad comparison

`Langlands.Geometry.Building.moyPrasadProductExistence` proves
`MoyPrasadProductExistenceStatement.{u}` at an arbitrary universe `u`. For
\(0<r\le s\le 2r\) in the weakly induced case, the two homomorphisms are
surjective onto their Lie quotients and have the respective depth-\(s\)
subgroups as kernels. The comparison over \(K=F^{\mathrm{ur}}\) is
`unramifiedMoyPrasadProductExistence_of`. Its prescribed restrictions and
uniqueness come from the ordered product construction.
[Comparison over \(K\)](KPMoyPrasadUnramifiedProductProof.md)

In a lift, write \(J_v,V_v\) for the group and Lie lattice at depth \(v\).
For a base-field point of depth \(r\), its extended point is fixed by
coefficient conjugation. Coefficient equivariance therefore implies that
the image class of this point has a representative \(X\in V_r\) with
\(\sigma X-X\in V_s\) for every \(\sigma\in\operatorname{Aut}(K/F)\).
Trace descent supplies a base-field vector whose extension differs from
\(X\) by an element of \(V_s\). Since \(V_s\subseteq V_r\), reflection of
depth membership puts the vector in the base-field depth-\(r\) lattice.
Reflection at depth \(s\) makes its class independent of the representative.
The map on these classes is multiplicative by the scalar extension square.
[Lie class descent](KPMoyPrasadLieClassDescent.md)

Conversely, an extended Lie class from the base field has a preimage \(g\) in
\(J_r\). Coefficient equivariance and the kernel over \(K\) give
\(g^{-1}\sigma(g)\in J_s\). The smooth depth-\(s\) model has connected
special fibre, so `IntegralModel.hasRationalCosetRepresentatives_baseChangeUnramified`
gives \(k\in J_s\) such that \(gk\) is the extension of a rational point.
This point has depth \(r\) by reflection and gives the prescribed class
because \(k\) is in the kernel. This proves surjectivity over \(F\).
The scalar extension square and reflection at depth \(s\) on both sides
give the kernel over \(F\).

The proof constructs the base-field map using the chosen apartment lift.
Transport at the identity and the equivariance premise over \(K\) give
the same square for every other lift. In each lift, uniqueness of the
specified map over \(K\) and injectivity on base-field Lie classes yield
uniqueness over \(F\). The lattice equality for every lift and depth
is `ParahoricBuildingData.moyPrasadDepthLie_eq_baseChange_inLift`.
[Comparison of lift lattices](KPMoyPrasadProductLift.md)

The source is Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
the proof of Theorem 13.5.1 under alternative (1), printed pp. 475–476,
PDF pp. 506–507. The registered book is
`kaletha-prasad-2023-bruhat-tits-new-approach` (SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`).
The group argument implements the fixed-coset step using the form of
Lemma 8.1.4 on rational points. On the Lie side the proof constructs
fixed representatives by integral trace-one averaging.
