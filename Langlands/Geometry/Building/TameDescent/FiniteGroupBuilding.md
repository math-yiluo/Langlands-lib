# Buildings and finite groups of automorphisms

This module states parts (1) and (3) of Kaletha–Prasad's Theorem 12.7.1 on
the building of the fixed points of a finite group of automorphisms, together
with the uniqueness that KP's proof establishes. It states them over the
maximal unramified extension \(K\) of a nonarchimedean local field, the field
over which the proof of tamely ramified descent applies the theorem. It also
states how such a group acts compatibly with unramified descent, and the
resulting theorem over a nonarchimedean local field, which is Prasad–Yu's main
theorem in the form used here. The module contains definitions and
statements only and proves none of them.

Sources.

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), cited as KP:
  the introduction to Chapter 12 (printed p.436, PDF p.467); §12.2.1 and
  §12.2.2 (printed pp.439–440, PDF pp.470–471); §12.3, Proposition 12.3.1 and 12.3.2
  (printed pp.443–445, PDF pp.474–476); Proposition 12.4.1 (printed p.446,
  PDF p.477); Theorem 12.7.1 and its proof (printed pp.458–459, PDF
  pp.489–490); the proof of Proposition 12.8.5 (printed pp.462–463, PDF
  pp.493–494); the proof of Theorem 12.9.2 (printed p.464, PDF p.495);
  Axiom 4.1.17 (printed p.162, PDF p.193) and Axiom 4.1.27 (printed p.165,
  PDF p.196); §9.2.1
  (printed pp.325–326, PDF pp.356–357).
- The authors' *Corrections and additions* (version of 1 November 2024),
  Chapter 12 (PDF pp.47–48). They replace Proposition 12.4.1 and its proof,
  replace the first sentence of Proposition 12.4.2, and replace the first
  paragraph of printed p.459, the step of the proof of Theorem 12.7.1 that
  passes from vertices to facets. They also make smaller changes to §12.2.3,
  §12.3.2 and the opening of §12.4, and move the last sentence of the first
  paragraph of the statement of Proposition 12.8.5 to after the first
  sentence of its second paragraph; the proof of Proposition 12.8.5 cited
  below is unchanged. They do not change the statement of Theorem 12.7.1.
  In Chapter 9 (PDF p.39) they revise §9.2.1 as described in the section on
  unramified descent below.
- G. Prasad and J.-K. Yu, *On finite group actions on reductive groups and
  buildings*, Invent. Math. 147 (2002), 545–560, cited as PY: Theorem 1.9
  with §1.9.3 (pp.555–557) and Theorem 2.1 (p.557).

## Setting and notation

KP Chapter 12 works over the fraction field \(K\) of a Henselian discrete
valuation ring with algebraically closed residue field. Here \(F\) is a
nonarchimedean local field and \(K\) = `inertiaFixedField F` is its maximal
unramified extension inside a separable closure, with the building data
`MaximalUnramified.BuildingData F` (the normalized valuation of \(F\),
extended to \(K\)). This \(K\) is such a field.

Buildings are reduced buildings throughout: `BuildingData.ReducedBuilding`,
the quotient of \(G(K) \times A(S)\) of KP Remark 7.6.5. KP state Theorem
12.7.1 for enlarged buildings \(\tilde B\). Under the reduction of §12.3.2
described below, KP write \(\mathcal B = B(H)^\Theta\) for the fixed points in
the reduced building and identify \(\tilde B(H)^\Theta\) with
\(V(Z_G) \times \mathcal B\) (printed p.445, PDF p.476), where \(Z_G\) is the
maximal \(K\)-split central torus of \(G\). The reduced statement is the
identification of \(B(G)\) with \(\mathcal B\).

Let \(H\) be a connected reductive group over \(K\), \(\Theta\) a finite group
whose order is not divisible by the residue characteristic \(p\), and
\(\theta : \Theta \to \operatorname{Aut} H\) an action by automorphisms of
group schemes (written \(t \mapsto \theta(t)\)).

- **The fixed-point group.** The group \(H^\Theta\) is given by a homomorphism
  \(c : C \to H\) with `IsFixedPointRepresentation θ c` (module
  `WeilRestriction`): \(c\) is a monomorphism, and a point of \(H\) factors
  through \(c\) exactly when it is fixed by every \(\theta(t)\). The group
  \(G = (H^\Theta)^0\) is given by a homomorphism \(j : G \to C\) whose
  underlying morphism of schemes is an open immersion, with \(G\) connected
  reductive. The inclusion \(G \to H\) is \(\varphi = c \circ j\) (Lean
  `j ≫ c`, first \(j\), then \(c\)). Since \(G\) is connected and \(j\) is
  an open immersion, \(j\) identifies \(G\) with the neutral component
  \((H^\Theta)^0\) of \(C \cong H^\Theta\): an open subgroup is also closed,
  so it contains the neutral component, and a connected one is contained in
  it. This presentation therefore needs no separate identity-component
  construction. Connected reductivity of \(G\) is supplied as a hypothesis;
  by PY Theorem 2.1 (or Richardson, cited in KP §12.2.2), \((H^\Theta)^0\)
  is reductive when \(p \nmid |\Theta|\).
- **The reduction of KP 12.3.2.** `IsCentralSplitToriCentral φ` says that for
  every split subtorus \(Z \to G\) that is central in \(G\), the composite
  \(Z \to G \to H\) is central in \(H\). Every split central torus of \(G\)
  lies in \(Z_G\), so this says that \(Z_G\) is central in \(H\). KP's proof
  of Theorem 12.7.1 begins: "As explained in 12.3.2, to prove this theorem we
  may (and will) assume that the maximal \(K\)-split central torus of \(G\) is
  central in \(H\)." In §12.3, KP replace \(H\) by the Levi subgroup
  \(M = Z_H(Z_G)\): Proposition 12.3.1 gives
  \(\tilde B(H)^\Theta = \tilde B(M)^\Theta\), and 12.3.2 shows that the group
  schemes \((H^\Theta_\Omega)^0\) and \((M^\Theta_\Omega)^0\) agree. The
  statements here carry the assumption as a hypothesis. For reduced buildings
  the hypothesis cannot be dropped: for \(H = \mathrm{SL}_2\) and \(\Theta\) of
  order 2 acting by conjugation with \(\operatorname{diag}(1, -1)\), \(G\) is
  the diagonal torus, \(B(G)\) is a point and \(B(H)^\Theta\) is an apartment.

## The action of \(\Theta\) on \(B(H)\)

KP §12.2.1 lets \(\Theta\) act on \(B(H)\) through compatibility with
isomorphisms (KP Axiom 4.1.17), with \(\theta(t)(h \cdot x) = \theta(t)(h)
\cdot \theta(t)(x)\). `MaximalUnramified.IsThetaBuildingAction F θ BH ρ` says
this of a group homomorphism \(\rho : \Theta \to \operatorname{Perm} B(H)\):
for every \(t\), \(\rho(t)\) is a chart isomorphism along the automorphism
\(\theta(t)\) of \(H(K)\) (`KPApartmentData.IsChartIso`). That is, there are
\(c_t \in H(K)\) and an affine automorphism \(e_t\) of the apartment
\(A(S_H)\) that carries the affine roots onto the affine roots, with
\(\rho(t)(g \cdot x) = \theta(t)(g)\, c_t \cdot e_t(x)\) for \(g \in H(K)\)
and \(x \in A(S_H)\). In particular \(\rho(t)(g \cdot y) = \theta(t)(g) \cdot
\rho(t)(y)\) for all \(y \in B(H)\).

Such a \(\rho\) is unique. If \(\rho\) and \(\rho'\) both qualify, then
\(\rho(t)^{-1}\rho'(t)\) is an \(H(K)\)-equivariant chart isomorphism of
\(B(H)\). It fixes every vertex \(v\): it maps \(v\) to a point fixed by the
parahoric subgroup of \(v\), whose fixed points are exactly \(v\) (KP
4.1.12(2), printed p.161, PDF p.192).
Being affine on apartments, it is then the identity. So the statements below,
which quantify over every such \(\rho\), concern KP's action.

## The fixed-point map

Let \(B_G\) and \(B_H\) be building data of \(G\) and \(H\) over \(K\), with
maximal split tori \(i_G : S \to G\) and \(i_H : S_H \to H\).

`MaximalUnramified.HasFixedPointApartmentComparison BG BH φ emb` is the
apartment clause for a map \(\iota\) = `emb` \(: B(G) \to B(H)\). Every
maximal \(K\)-split torus of \(G\) is \(g S g^{-1}\) for some \(g \in G(K)\),
and its apartment is the image of the chart \(x \mapsto g \cdot x\) of
\(A(S)\) (`IntegerValuationBuildingData.translatedApartmentMap`). The clause
says: for every \(g \in G(K)\) there are

- \(h \in H(K)\) and a homomorphism of tori \(f : S \to S_H\) with
  \(\operatorname{Int}(h) \circ i_H \circ f = \varphi \circ \operatorname{Int}(g)
  \circ i_G\). So \(T = h S_H h^{-1}\) is a maximal \(K\)-split torus of \(H\)
  containing \(\varphi(g S g^{-1})\), and \(f\) is this inclusion read through
  the two conjugations;
- an affine map \(a : A(S) \to A(S_H)\) with \(\iota(g \cdot x) = h \cdot
  a(x)\), so \(\iota\) maps the apartment of \(g S g^{-1}\) into the apartment
  of \(T\) by an affine map;
- whose linear part is the map induced by \(f\) on real cocharacters:
  \(\vec a \circ q_G = q_H \circ f_*\), where \(f_*\) = `cocharacterMapReal f`
  and \(q_G, q_H\) are the quotient maps by the subspaces annihilated by the
  roots (`rootAnnihilator`), over which the reduced apartments are affine
  spaces.

Both buildings use the same valuation of \(K\), so no normalization factor
occurs, in contrast with the clauses of the modules `BuildingDescent` and
`WeilRestriction`.

`MaximalUnramified.IsFixedPointEmbedding BG BH φ ρ emb` collects the
properties of \(\iota\) in Theorem 12.7.1(1):

- `injective`: \(\iota\) is injective;
- `equivariant`: \(\iota(g \cdot x) = \varphi(g) \cdot \iota(x)\) for
  \(g \in G(K)\);
- `range_eq`: the image of \(\iota\) is the set of points fixed by every
  \(\rho(t)\);
- `apartments`: the apartment clause above.

**Relation to KP's part (1).** KP's part (1) asserts a \(G(K)\)-equivariant
bijection \(\tilde B(G) \to \tilde B(H)^\Theta\) identifying the apartment
\(\tilde A(S)\) with \(\tilde B(Z_H(S))^\Theta\) for each maximal
\(K\)-split torus \(S\) of \(G\). The single-apartment form of the clause comes
from the corrected Proposition 12.4.1 (corrections, PDF p.47): for a
\(\Theta\)-fixed point \(x\) of \(\tilde B(Z_{H'}(S))\), where \(H'\) is the
derived subgroup of \(H\), and *any* apartment \(A\) of that building
containing \(x\), one has \(A^\Theta = V(S') + x = \tilde B(Z_{H'}(S))^\Theta\),
with \(S'\) the maximal subtorus of \(S\) in \((H'^\Theta)^0\). So the image
of the apartment of \(S\) lies in a single apartment of \(B(H)\), that of a
maximal \(K\)-split torus containing \(S\). In KP's proof, Propositions
12.4.6 and 4.4.3 give the identification of \(A(S)\) with
\(\tilde B(Z_{H'}(S))^\Theta\) as an affine map covering the identity on
\(V(S)\), which is the linear part stated above.

## Parahoric subgroups

`MaximalUnramified.HasZeroParahoricComparison BG BH φ emb` says: for all
data \(E_G, E_H\) of KP Definition 2.6.23(1) (`UnramifiedZeroDatum`) and all
\(x \in B(G)\),
\[
  G(K)^0 \cap G(K)_x \;=\; \varphi^{-1}\bigl(H(K)^0 \cap H(K)_{\iota(x)}\bigr)
  \cap G(K)^0 .
\]
Here \(G(K)^0\) and \(H(K)^0\) are `UnramifiedZeroDatum.zeroPoints`, the
groups \(G(K)^\natural \cdot T(K)^0\) of Definition 2.6.23(1), and
\(G(K)_x\), \(H(K)_{\iota(x)}\) are the fixers in the reduced buildings
(`IntegerValuationBuildingData.fixer`). The Library theorem
`unramifiedZeroPointsIndependence` proves that `zeroPoints` does not depend
on the datum \(E\), so the clause is a statement about \(\iota\) alone.

The group \(G(K)^0 \cap G(K)_x\) is the parahoric subgroup \(G(K)^0_x\):
\(G(K)^0\) lies in the subgroup \(G(K)^1\) of KP §4.3, which acts trivially on
the central directions, so on \(G(K)^0\) fixing \(x\) in the reduced building
is the same as fixing a lift of \(x\) in the enlarged one. Likewise for \(H\).

**Relation to KP's part (3).** KP state part (3) for facets:
\(G(K)^0_{\mathcal F} = H(K)^0_{\mathcal F'} \cap G(K)^0\) for a facet
\(\mathcal F\) of \(B(G)\) and the corresponding facet \(\mathcal F'\) of
\(B(H)^\Theta\) (part (2)). The parahoric subgroup of a facet is that of any
of its points, so for \(x \in \mathcal F\), part (3) gives the displayed
equality, read with \(\varphi\) as the inclusion \(G(K) \subseteq H(K)\). The
pointwise form is the one the proof of Proposition 12.8.5 uses: there
\(U_a(K) \cap G(K)^0_x\) is computed as \((U^H_B(K) \cap H(K)^0_x)^\Theta\)
"according to Theorem 12.7.1" (printed p.463, PDF p.494). Given the
equivariance of \(\iota\), the displayed equality also says that
\(G(K)^0_x\) maps into \(H(K)^0\).

## The theorem over \(K\)

`FiniteGroupBuildingStatement` asserts: let \(F\) be a nonarchimedean local
field, \(K\) = `inertiaFixedField F`, \(H\) connected reductive over \(K\),
\(\Theta\) a finite group with \(p \nmid |\Theta|\) (`¬ ringChar 𝓀[F] ∣
Nat.card Θ`, where `𝓀[F]` is the residue field of \(F\); the residue field of
\(K\) is an algebraic closure of it),
\(\theta : \Theta \to \operatorname{Aut} H\), \(c : C \to H\) representing
\(H^\Theta\), \(j : G \to C\) an open immersion from a connected reductive
\(G\), with `IsCentralSplitToriCentral (j ≫ c)`. Then for all building data
\(B_H\) of \(H\) and \(B_G\) of \(G\) over \(K\) and every \(\rho\) with
`IsThetaBuildingAction F θ BH ρ` there is a map \(\iota : B(G) \to B(H)\)
such that

- `IsFixedPointEmbedding BG BH (j ≫ c) ρ ι` (part (1));
- `HasZeroParahoricComparison BG BH (j ≫ c) ι` (part (3), pointwise);
- every \(\iota'\) with `IsFixedPointEmbedding BG BH (j ≫ c) ρ ι'` equals
  \(\iota\).

**Uniqueness.** KP's proof announces that, under the assumption of 12.3.2,
"there is a unique \(G(K)\)-equivariant polysimplicial isomorphism
\(\mathcal B \to B(G)\)" (printed p.458, PDF p.489). The uniqueness clause
here is among maps with the properties of `IsFixedPointEmbedding`, which are
affine on apartments. Why it holds: if \(\iota\) and \(\iota'\) qualify, then
\(\psi = \iota^{-1} \circ \iota'\) is a \(G(K)\)-equivariant bijection of
\(B(G)\). It fixes every vertex \(v\) of \(B(G)\), since \(\psi(v)\) is fixed
by the parahoric subgroup of \(v\), whose only fixed point is \(v\). So
\(\iota\) and \(\iota'\) agree on vertices. On a closed chamber of an
apartment of \(B(G)\) both are affine maps into apartments of \(B(H)\); with a
metric as in KP §4.2, apartments are convex and Euclidean, and geodesics are
unique, so both maps send each point of the chamber, an iterated convex
combination of its vertices, to the same point.

**Independence of the data.** By KP Proposition 6.2.6 (printed p.216, PDF
p.247) the valuations of the root datum compatible with \(\omega\) are unique
up to equipollence, and maximal split tori are conjugate, so the reduced
building defined by building data over \(K\) does not depend on the data up
to equivariant isomorphism. Quantifying over all data \(B_G\), \(B_H\)
therefore states the theorem for KP's buildings.

This module does not state parts (2), (4) and (5) of Theorem 12.7.1 or Remark
12.7.2. The proofs that use the theorem here, tamely ramified descent of the
building and of Moy–Prasad groups (KP Theorem 12.9.2 and Proposition 12.9.4,
through the proof of Proposition 12.8.5), use parts (1) and (3). The metric
statement of tamely ramified descent in the module `BuildingDescent` follows
from the fixed-point description, because the fixed points of a group of
isometries form a closed convex subset.

## \(\Theta\) and unramified descent

`ThetaUnramifiedDescentStatement` concerns a group over a nonarchimedean local
field \(k\) and its base change to \(K\) = `inertiaFixedField k`. It asserts:
let \(\mathfrak B\) be a valid KP building assignment, \(H\) connected
reductive over \(k\), \(\Theta\) a group acting on \(H\) by \(\theta\), and
\(\rho : \Theta \to \operatorname{Perm} B(H)\) such that each \(\rho(t)\) is
an isomorphism of buildings with \(\rho(t)(g \cdot y) = \theta(t)(g) \cdot
\rho(t)(y)\) (`ValuationBuildingData.IsEquivariantBuildingIso`). Let
\((C, \Gamma, e)\) be data of unramified descent for \(H\) as in KP Axiom
4.1.27: building data \(C\) of \(H_K\) over \(K\), a semilinear action
\(\Gamma\) of \(\operatorname{Gal}(K/k)\) on \(B(H_K)\)
(`MaximalUnramified.SemilinearApartmentData`), and an injective map
\(e : B(H) \to B(H_K)\), equivariant along \(H(k) \subseteq H(K)\)
(`rationalExtend`), onto the \(\Gamma\)-fixed points, satisfying the apartment
clause `KPBuildingDatum.HasUnramifiedApartmentComparison`. Assume moreover
that each \(\Gamma(\sigma)\) is a chart isomorphism along the coefficient
conjugation \(\sigma\) of \(H(K)\): there are \(c_\sigma \in H(K)\) and an
affine automorphism \(a_\sigma\) of the apartment of \(C\), carrying affine
roots onto affine roots, with \(\Gamma(\sigma)(g \cdot x) = \sigma(g) c_\sigma
\cdot a_\sigma(x)\) (`KPApartmentData.IsChartIso` along
`rationalConjugate k K H σ`). Then there is
\(\rho_K : \Theta \to \operatorname{Perm} B(H_K)\) such that

- `IsThetaBuildingAction` holds for \(\rho_K\) and the base-changed action
  \(t \mapsto \theta(t)_K\) on \(H_K\);
- \(\rho_K(t)\) commutes with \(\Gamma(\sigma)\) for all \(t\) and
  \(\sigma \in \operatorname{Gal}(K/k)\);
- \(e \circ \rho(t) = \rho_K(t) \circ e\).

This makes explicit a step of KP's proof of Theorem 12.9.2 (printed p.464,
PDF p.495), which computes \(B(H_K)^{\Theta \times \Gamma}\) both as
\((B(H_K)^\Theta)^\Gamma\) and as \((B(H_K)^\Gamma)^\Theta\) and identifies
\(B(H_K)^\Gamma\) with \(B(H)\) compatibly with \(\Theta\).

**The hypothesis on \(\Gamma\).** In KP the action of
\(\operatorname{Gal}(K/k)\) on \(B(H_K)\) is the action of Axiom 4.1.27
(printed p.165, PDF p.196), constructed in §9.2.1 (printed pp.325–326, PDF
pp.356–357) from Proposition 7.9.5: it is by building automorphisms with
\(\gamma(g \cdot x) = \gamma(g) \cdot \gamma(x)\), and for every apartment
\(A\) the map \(A \to \gamma(A)\) is affine. The corrections to §9.2.1
(corrections PDF p.39) replace the argument that the orbits are finite and
add a paragraph on fixed points of bounded subgroups; they do not change
this. The chart-isomorphism hypothesis records these properties. The fields
of `SemilinearApartmentData` do not imply them: the field `apartment` is
only a permutation of the apartment, intertwining the normalizer action and
the zero-depth root filtrations. Such permutations need not be affine. For
example, let \(E/k\) be unramified quadratic, \(H = R_{E/k}\mathrm{SL}_2\),
and let \(\Theta\) of order 2 act through the nontrivial automorphism of
\(E/k\). The normalizer of the diagonal torus of \(H_K\) acts on its apartment
\(\mathbb R^2\) through the affine Weyl group, which is simply transitive on
the open chambers. Take a permutation of the interior of one chamber that
fixes the diagonal, transport it to the other chambers by the affine Weyl
group, and extend it by the identity on the walls. The result commutes with
the normalizer and preserves the zero-depth filtrations, which are constant
on open chambers. Conjugating the genuine \(\Gamma\) by a suitable non-affine
permutation of this kind keeps the fixed locus and the apartment clause. The
conjugated action then no longer commutes with \(\rho_K\), since both the
Frobenius and \(\Theta\) act on \(\mathbb R^2\) by swapping the coordinates.
The coefficient action that the Library uses in
`KPBuildingDatum.SatisfiesUnramifiedDescent`
(`UnramifiedBuildingDescent.semilinearData`, built from
`KPApartmentData.galoisAction`) satisfies the hypothesis with
\(c_\sigma = 1\): `KPApartmentData.galoisAffineAction` is the same action
by affine equivalences, and `KPApartmentData.transportedRoots_galoisAffineAction`
states that it carries affine roots onto affine roots.

Why it holds. \(\rho_K(t)\) is the action of the \(K\)-automorphism
\(\theta(t)_K\) given by compatibility with isomorphisms (KP Axiom 4.1.17).
For \(\sigma \in \operatorname{Gal}(K/k)\), \(\theta(t)_K\) commutes with the
conjugation of coefficients by \(\sigma\) on \(H(K)\), because \(\theta(t)\)
is defined over \(k\). Since \(\Gamma(\sigma)\) is a chart isomorphism along
\(\sigma\), \(\Gamma(\sigma)\rho_K(t)\Gamma(\sigma)^{-1}\)
is again an equivariant chart isomorphism along \(\theta(t)_K\), and equals
\(\rho_K(t)\) by the uniqueness argument of the section on the action of
\(\Theta\). So \(\rho_K(t)\) preserves the \(\Gamma\)-fixed points, and its
restriction to \(B(H)\) through \(e\) is an isomorphism of buildings
equivariant along \(\theta(t)\). Such an isomorphism is unique by the same
rigidity, which the module `GaloisAction` states for the identity
automorphism (`EquivariantBuildingAutomorphismStatement`), so it is
\(\rho(t)\).

## The theorem over a local field

`KPBuildingAssignment.HasFixedPointApartmentComparison 𝔅 k hG hH φ emb` and
`KPBuildingAssignment.IsFixedPointEmbedding 𝔅 k hG hH φ ρ emb` are the
apartment clause and the properties of the fixed-point map, as above, for
the building data that \(\mathfrak B\) assigns to \(G\) and \(H\) over a
nonarchimedean local field \(k\). Equivariance is along \(\varphi : G(k) \to
H(k)\).

`FiniteGroupLocalBuildingStatement` asserts: let \(\mathfrak B\) be valid and
satisfy `KPBuildingAssignment.SatisfiesUnramifiedDescent` (module
`BuildingDescent`), \(k\) a nonarchimedean local field, \(H\) connected
reductive over \(k\), \(\Theta\) finite with \(p \nmid |\Theta|\), \(\theta\),
\(c : C \to H\) representing \(H^\Theta\), \(j : G \to C\) an open immersion
from a connected reductive \(G\), and assume `IsCentralSplitToriCentral` for
the base change of \(c \circ j\) to \(K\) = `inertiaFixedField k`: every
\(K\)-split central torus of \(G_K\) is central in \(H_K\). Then for every
\(\rho\) such that each \(\rho(t)\) is an isomorphism of buildings
equivariant along \(\theta(t)\), there is \(\iota : B(G) \to B(H)\) with
`𝔅.IsFixedPointEmbedding k hG hH (j ≫ c) ρ ι`.

**Relation to Prasad–Yu.** PY Theorem 1.9 asserts, over a Henselian discretely
valued field with perfect residue field and for enlarged buildings, a
\(G(k)\)-equivariant toral map \(\tilde B(G) \to \tilde B(H)\) with image
\(\tilde B(H)^\Theta\), unique up to translation by \(V(Z(G)^0)\) and
compatible with unramified base change. "Toral" (after Landvogt) means: for
every maximal \(k\)-split torus \(S_0\) of \(G\) there is a maximal
\(k\)-split torus \(T\) of \(H\) containing \(S_0\) such that the map sends
the apartment of \(S_0\) into that of \(T\) by an affine map. This is the
apartment clause. The statement here is its reduced form, with the
hypothesis of KP 12.3.2 over \(K\). PY §1.9.3 proves the theorem over
\(k\) from the strictly Henselian case: one chooses a map over \(K\)
equivariant for \(\operatorname{Gal}(K/k)\) and restricts it to Galois-fixed
points, checking the apartment clause over \(k\) by its lemma there. In the
reduced setting the map over \(K\) is unique (`FiniteGroupBuildingStatement`),
hence Galois-equivariant, and `ThetaUnramifiedDescentStatement` provides the
action of \(\Theta\) over \(K\) compatible with unramified descent.

**The hypothesis over \(K\).** Imposing the centrality hypothesis over \(K\)
rather than over \(k\) is what lets the theorem over \(K\) be applied to
\(G_K \subseteq H_K\). It is stronger than the hypothesis over \(k\): for
\(H = \mathrm{GL}_2\) over \(k\) with \(p \ne 2\), \(\Theta\) of order 2
acting by conjugation with \(t_0 = \begin{pmatrix} 0 & 1 \\ \varepsilon & 0
\end{pmatrix}\) for a non-square unit \(\varepsilon\), \(G\) is the
centralizer of \(t_0\), the torus \(R_{k'/k}\mathbb G_m\) with
\(k' = k(\sqrt\varepsilon)\) unramified. Its maximal split central torus is
the centre of \(\mathrm{GL}_2\), which is central in \(H\); but \(G_K\) is a split torus of rank
2, not central in \(H_K\). In the application to tamely ramified descent,
\(H = R_{l/k'}(G_l)\) with \(\Theta = \operatorname{Gal}(l/k')\) (module
`WeilRestriction`), the hypothesis over \(K\) holds: \(G_K\) maps into
\(H_K = R_{L/K}(G_L)\), and the centre of \(G_K\) maps into the centre
\(R_{L/K}(Z(G_L))\) of \(H_K\).
