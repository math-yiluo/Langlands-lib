# The Galois action on the building of a base change

This module states the action of \(\operatorname{Gal}(l/F)\) on the reduced
building \(B(G_l)\) in a KP building assignment, for a finite Galois extension
\(l/F\) of nonarchimedean local fields. It also states the rigidity result that
makes this action unique, and it records that the hypothesis used for the
local-field structure of \(l\) pins down that structure. The module contains
definitions and statements; it proves only the two auxiliary facts
`isConnectedReductive_baseChanged` and `isAffineHom_baseChanged`.

Sources: Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), cited as
KP, read together with the authors' *Corrections and additions* (version of
1 November 2024). Three of these corrections concern passages used below. They
revise the wording of Axiom 4.1.9 (corrections, PDF p.27). They replace the
proof of Corollary 4.2.21 (PDF p.29). They also replace one paragraph of
§9.2.1 and add another at its end (PDF p.39). This page follows the corrected
text.

## The local-field structure of \(l\)

`IsValuationExtension F l` says that the valuative relation of \(l\) restricts
along \(F \to l\) to the valuative relation of \(F\):
\(\iota(x) \le_v \iota(y) \iff x \le_v y\) for \(x, y \in F\).

The statements below take an arbitrary structure of nonarchimedean local field
on \(l\) (`ValuativeRel l`, `TopologicalSpace l`, `IsNonarchimedeanLocalField l`)
subject to `IsValuationExtension F l`.
`FiniteExtensionLocalFieldAgreementStatement` asserts that for a finite
extension \(l/F\) this is no more general than the spectral structure of
`Langlands.LocalField.FiniteExtension`. The valuative relation equals
`LocalField.FiniteExtension.valuativeRel F l`, and the topology equals the
topology of the spectral norm `LocalField.FiniteExtension.normedField F l`.
In Lean the second equation has the explicit right-hand side
`(LocalField.FiniteExtension.normedField F l).toNormedField.toUniformSpace.toTopologicalSpace`,
the projection used in `Langlands.LocalField.FiniteExtensionModuleTopology`.
The module states this and does not prove it.

Why it holds: two valuative relations on \(l\) are equal exactly when the
valuations are equivalent, that is, when they have the same valuation ring.
The ring of integers \(\mathcal O_F\) is Henselian, because \(F\) is complete.
So its integral closure in \(l\) is a local ring, and it is the only valuation
ring of \(l\) lying over \(\mathcal O_F\). This is the classical uniqueness of
the extension of the valuation of a complete field to a finite extension. The
spectral valuation also extends
the valuation of \(F\) (`LocalField.FiniteExtension.algebraMap_vle_iff`), so
the two relations agree. A nonarchimedean local field carries the valuative
topology of its relation (`IsValuativeTopology` is a parent of
`IsNonarchimedeanLocalField`), so the two topologies agree as well.

Consequently every \(\sigma \in \operatorname{Gal}(l/F)\) preserves the
valuation of \(l\), since the valuation \(v \circ \sigma\) also extends that of
\(F\).

## The base-changed group and its building

- `isConnectedReductive_baseChanged` proves that \(G_l\)
  (`GaloisPointComparison.baseChanged F l G`) is connected reductive when
  \(G\) is. The proof applies the Library theorem
  `connectedReductiveFieldExtensionStatement`.
- `isAffineHom_baseChanged` makes \(G_l\) affine over \(l\) when \(G\) is
  affine over \(F\). It is an instance, because a pullback of an affine
  morphism is affine.
- `KPBuildingAssignment.baseChangeBuildingData 𝔅 F l G hG` and
  `baseChangeBuilding` are the building data and the reduced building that the
  assignment \(\mathfrak B\) gives to \(G_l\) over \(l\). For \(B(G_l)\) the
  assignment uses the valuation of \(l\) itself, normalized for \(l\) and not
  for \(F\).

## The Galois action

`KPBuildingAssignment.IsGaloisBuildingAction 𝔅 F l G hG ρ` says that a group
homomorphism
\(\rho : \operatorname{Gal}(l/F) \to \operatorname{Perm} B(G_l)\) is an
action of the required kind: for every \(\sigma\),

- \(\rho(\sigma)\) is an isomorphism of buildings
  (`ValuationBuildingData.IsBuildingIso`): it maps facets onto facets and
  apartments onto apartments, and it is affine on each apartment;
- \(\rho(\sigma)(g \cdot y) = \sigma(g) \cdot \rho(\sigma)(y)\) for
  \(g \in G(l)\) and \(y \in B(G_l)\). Here \(\sigma(g)\) is
  `rationalConjugate F l G σ g`, the action of \(\sigma\) on the coefficients
  of the \(l\)-points of \(G_l = G \times_F l\). By `rationalConjugate_mul`
  this is a left action, so the condition is compatible with \(\rho\) being a
  homomorphism.

This is the action of \(\operatorname{Gal}(l/k)\) on \(B(G_l)\) whose fixed
locus KP Theorem 12.9.2 identifies with \(B(G)\) (printed p.464, PDF p.495).
KP §12.9.1 (printed pp.463–464, PDF pp.494–495) sets up the valuation of
\(k\), its unique extension to \(l\) and the ramification index; it does not
itself construct the action. The semilinearity law is the
one in the opening paragraph of §9.2.1 (printed p.325, PDF p.356). There
Proposition 7.9.5 gives the Galois group \(\Gamma\) of the maximal unramified
extension \(K/k\) an action on \(B(G_K)\) by building automorphisms with
\(\gamma(g \cdot x) = \gamma(g) \cdot \gamma(x)\) for \(g \in G(K)\) and
\(x \in B(G_K)\). Here the action comes instead from Axiom 4.1.17
(compatibility with isomorphisms, printed p.162, PDF p.193), applied to the
field automorphisms \(\sigma\) of \(l\). The corrections at PDF p.39 replace the
paragraph of §9.2.1 on finiteness of \(\Gamma\)-orbits (printed p.326) and add
a paragraph on \(\Gamma\)-stable fixed points. The opening formula is
unchanged.

`GaloisBuildingActionStatement` asserts that in a valid assignment
such a \(\rho\) exists, for every nonarchimedean local field \(F\), every
finite Galois extension \(l/F\) with `IsValuationExtension F l`, and every
connected reductive \(G\) over \(F\).

`GaloisBuildingActionUniquenessStatement` asserts that in a valid assignment
any two such actions are equal.

## Rigidity

`EquivariantBuildingAutomorphismStatement` asserts the following. Let
\(\mathfrak B\) be a valid assignment and \(G\) connected reductive over \(F\).
An isomorphism of buildings \(\Phi : B(G) \to B(G)\) with
\(\Phi(g \cdot y) = g \cdot \Phi(y)\) for \(g \in G(F)\) is the identity.
In Lean the hypothesis is
`ValuationBuildingData.IsEquivariantBuildingIso B B (MonoidHom.id _) Φ`.

KP has two related results. Corollary 4.2.21 (printed p.175, PDF p.206) says
that the only \(G(k)\)-equivariant self-isometry of \(B\) is the identity. The
corrections (PDF p.29) replace its proof. Let \(x\) be a vertex. By 4.1.12(2)
(printed p.161, PDF p.192), \(x\) is the unique point of \(B\) fixed by the
parahoric subgroup \(G(k)^0_{\{x\}}\), so an equivariant map fixes \(x\).
Lemma 4.2.20 says that the convex hull of a \(G(k)\)-orbit is all of \(B\), and
this shows that the isometry is the identity. Lemma 14.0.5 (printed
pp.491–492, PDF pp.522–523) uses Corollary 4.2.21 to prove the uniqueness of
the transport-of-structure map. There the composite of two such maps has
identity derivative on every apartment, and is therefore an isometry.

The statement here extends Corollary 4.2.21 from isometries to isomorphisms of
buildings, which may be any affine map on each apartment. This is the form the
Galois action needs: Axiom 4.1.17, in the Library's
`KPBuildingAssignment.HasIsomorphismCompatibility`, supplies equivariant
isomorphisms of buildings but prescribes neither their derivatives nor a
composition law.

Why the extension holds. The argument keeps the vertex step of the corrected
proof of Corollary 4.2.21 and replaces its metric step by an argument with
facets. It uses three facts from 4.1.12 (printed p.161, PDF p.192), which KP
derives from Axiom 4.1.9 and Proposition 1.5.13 (printed p.60, PDF p.91). In
Proposition 1.5.13, part (1) says that any two apartments containing a facet
are carried to each other by a group element fixing the vertices of that
facet; this is the source of fact (3) below. Parts (2) and (3) say that the
stabilizer of a facet is its parabolic subgroup and that the fixed points of
this parabolic subgroup are the faces of the facet; these are the source of
facts (1) and (2). In its corrected wording, Axiom 4.1.9 says that \((I, N)\) is a
saturated Tits system in \(G(k)^0\) whose associated restricted building is
\(B(G)\), and that the stabilizer \(G(k)^0_{\mathcal F}\) of a facet
\(\mathcal F\) is a parabolic subgroup of this Tits system. The three facts
are, for every facet \(\mathcal F\):

- (1) \(G(k)^0_{\mathcal F}\) fixes \(\mathcal F\) pointwise;
- (2) the set of points of \(B(G)\) fixed by \(G(k)^0_{\mathcal F}\) is the
  closure \(\overline{\mathcal F}\);
- (3) \(G(k)^0_{\mathcal F}\) acts transitively on the apartments containing
  \(\mathcal F\).

The proof has three steps.

- **Vertices.** Let \(x\) be a vertex. The group \(G(k)^0_{\{x\}}\) fixes
  \(x\), so by equivariance it fixes \(\Phi(x)\). By (2), \(\Phi(x) = x\).
- **Chambers.** Let \(C\) be a chamber. By (1), \(G(k)^0_C\) fixes \(C\)
  pointwise. By equivariance it fixes \(\Phi(C)\) pointwise, so
  \(\Phi(C) \subseteq \overline C\) by (2). Now \(\Phi\) maps facets onto
  facets, and it is an affine bijection from each apartment onto an apartment.
  So \(\Phi(C)\) is a facet of the same dimension as \(C\) contained in
  \(\overline C\). Hence \(\Phi(C) = C\).
- **Points of a chamber.** Let \(A\) be an apartment containing \(C\). Then
  \(\Phi(A)\) is an apartment containing \(\Phi(C) = C\). By (3) some
  \(g \in G(k)^0_C\) carries \(A\) onto \(\Phi(A)\). It acts affinely and fixes
  \(\overline C\) pointwise. So a convex combination of points of
  \(\overline C\) is the same point whether it is formed in \(A\) or in
  \(\Phi(A)\). Every point of \(\overline C\) is a convex combination of the
  vertices of the polysimplex \(\overline C\). The map
  \(\Phi : A \to \Phi(A)\) is affine and fixes these vertices, so it fixes
  \(\overline C\) pointwise.

Every point of \(B(G)\) lies in the closure of a chamber, so \(\Phi\) is the
identity. If \(B(G)\) is a point there is nothing to prove.

How the statements fit together:

- **Uniqueness from rigidity.** Let \(\rho\) and \(\rho'\) be two actions. For
  each \(\sigma\), \(\rho'(\sigma) \circ \rho(\sigma)^{-1}\) is an isomorphism
  of buildings of \(B(G_l)\) that commutes with \(G(l)\). Apply rigidity to
  \(G_l\) over \(l\).
- **Existence.** Every \(\sigma\) preserves the valuation of \(l\) (see
  above), and \(\sigma\) lifts to an isomorphism from the base change of
  \(G_l\) along \(\operatorname{Spec}\sigma\) to \(G_l\), since \(G_l\) is
  defined over \(F\). Axiom 4.1.17 then gives an isomorphism of buildings
  \(\Phi_\sigma\) that is semilinear for \(\sigma\). Rigidity applied to
  \(\Phi_\sigma \Phi_\tau \Phi_{\sigma\tau}^{-1}\) gives the composition law.

Uniqueness is stated separately because it transfers statements about one
action to every action. KP's proof of Theorem 12.9.2 (printed p.464, PDF
p.495) computes the fixed loci of specific actions, obtained from Weil
restriction and from unramified descent. By uniqueness, the fixed-locus
conclusion of Theorem 12.9.2 then holds for every action satisfying the
semilinearity and building-isomorphism conditions of this module.
