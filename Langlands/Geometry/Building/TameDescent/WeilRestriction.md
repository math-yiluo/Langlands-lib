# The building of a Weil restriction

This module states Kaletha–Prasad's comparison of the building of a Weil
restriction with the building of the original group, KP Proposition 9.11.1(1),
in a KP building assignment. The module defines the Weil restriction, its
group of rational points and its evaluation map, and states the comparison. It
also defines when a homomorphism represents the fixed points of a group of
automorphisms, and states that for a finite Galois extension \(l/k\) and a
group \(G\) over \(k\) the Galois group acts on \(R_{l/k}(G_l)\) with
fixed points \(G\). It proves only that the Weil restriction is connected
reductive, by applying a Library theorem, and that base change preserves being
locally of finite type.

Source: Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), cited as
KP: §9.11 and Proposition 9.11.1(1) with its proof (printed pp.385–386, PDF
pp.416–417), which uses the induction formula of §7.9.1. It is read together
with the authors' *Corrections and additions* (version of 1 November 2024).
Their entries for Chapters 7 and 9 do not change the text of §7.9.1 or §9.11.
Two of these entries bear on the argument. A sentence added to the opening of
Chapter 7 (corrections, PDF p.33) assumes assertion AS 5 of Axiom 4.1.6
throughout that chapter; Proposition 9.4.35 proves it when the residue field
is perfect, as it is for the local fields here. The corrections to §9.2.1
(PDF p.39) revise the argument for unramified descent, which the statement
below takes as a hypothesis (see "The statement").

KP write \(H\) for the group over \(\ell\) and \(G = R_{\ell/k} H\). This
module keeps the letter \(G\) for the group over \(l\), as in the other modules
of `Langlands.Geometry.Building.TameDescent`, and writes
\(H = R_{l/k}(G)\).

## The Weil restriction

Let \(l/k\) be a finite extension of fields and \(G\) an affine group scheme
over \(l\), locally of finite type.

- `weilRestriction k l G` is the Weil restriction \(R_{l/k}(G)\), the Library
  group scheme `AffineWeil.groupScheme k l G` over \(k\).
- `weilRationalPointsEquiv k l G` is the group isomorphism
  \(R_{l/k}(G)(k) \cong G(l)\) (`AffineWeil.rationalPointsEquiv`).
- `weilEvaluation k l G` is the evaluation homomorphism
  \(R_{l/k}(G)_l \to G\) over \(l\) (`AffineWeil.evaluation`). It is the
  counit of the adjunction between base change along \(k \to l\) and Weil
  restriction. On \(l\)-points it sends the \(l\)-point of \(R_{l/k}(G)_l\)
  determined by \(g \in G(l)\) back to \(g\).
- `isConnectedReductive_weilRestriction` proves that \(R_{l/k}(G)\) is
  connected reductive when \(G\) is and \(l/k\) is separable. The proof applies
  the Library theorem `AffineWeil.isConnectedReductive_restriction`. A
  connected reductive group is smooth, hence locally of finite type, so the
  definitions apply to it.

## The building of \(H = R_{l/k}(G)\)

Now let \(\mathfrak B\) be a KP building assignment, \(k\) a nonarchimedean
local field, \(l\) a nonarchimedean local field that is a finite separable
extension of \(k\), and \(G\) connected reductive over \(l\).

- `KPBuildingAssignment.weilBuildingData 𝔅 k l G hG` is the building data
  that \(\mathfrak B\) assigns to \(H\) over \(k\), and
  `KPBuildingAssignment.weilBuilding` is the reduced building \(B(H)\).
- \(B(G)\) is `𝔅.building l G hG`, the reduced building over \(l\).

### The apartment clause

`KPBuildingAssignment.HasWeilApartmentComparison 𝔅 k l G hG e Φ` says the
following about a map \(\Phi : B(H) \to B(G)\). Write \(B\) for the building
data of \(H\) and \(C\) for those of \(G\), with maximal split tori
\(i_B : S \to H\) over \(k\) and \(i_C : S_C \to G\) over \(l\). Every
apartment of \(B(H)\) is the image of a chart \(x \mapsto g \cdot x\) of
\(A(S)\) with \(g \in H(k)\), as in the module `BuildingDescent`. For every
\(g \in H(k)\) there are

- \(h \in G(l)\) and a homomorphism of tori \(f : S_l \to S_C\) with
  \(\operatorname{Int}(h) \circ i_C \circ f =
  \operatorname{ev} \circ (\operatorname{Int}(g) \circ i_B)_l\), where
  \(\operatorname{ev}\) is `weilEvaluation k l G`. So the maximal
  \(k\)-split torus \(g S g^{-1}\) of \(H\) is carried by the evaluation into
  the maximal \(l\)-split torus \(h S_C h^{-1}\) of \(G\), and \(f\) records
  this map in the two charts;
- an affine map \(a : A(S) \to A(S_C)\) with
  \(\Phi(g \cdot x) = h \cdot a(x)\);
- whose linear part is \(e\) times the map induced by \(f\) on real
  cocharacters: \(\vec a \circ q_B = e \cdot q_C \circ f_* \circ \beta\).
  Here \(q_B\) and \(q_C\) are the quotient maps by the subspaces annihilated
  by the roots (`rootAnnihilator`), \(\beta\) is
  `splitCocharacterBaseChange` and \(f_*\) is `cocharacterMapReal f`. This is
  the same form as the apartment clause of `BuildingDescent`.

**The torus correspondence.** In KP's proof a maximal \(l\)-split torus
\(T\) of \(G\) is viewed as a split \(k\)-torus \(T_0\), with
\((T_0)_l = T\). The image of the unit \(T_0 \to R_{l/k}(T)\) is the
maximal \(k\)-split subtorus of \(R_{l/k}(T) \subseteq H\), and it is a
maximal \(k\)-split torus of \(H\). By the triangle identity of the
adjunction, the composite \((T_0)_l \to R_{l/k}(T)_l \to T\) of the base-changed
unit with the evaluation is the identity. So the evaluation maps this maximal
\(k\)-split torus of \(H\), after base change to \(l\), isomorphically onto
\(T\). The first item of the clause expresses this correspondence without
naming \(T_0\).

**The factor \(e\).** KP fix one valuation \(\omega\) on \(k\) and use its
extension to \(l\) for both buildings. In that normalization the
identification \(A(S, H) = A(S, G)\) of the proof is the identity on
cocharacters. The Library's building data use the normalized valuation of each
field: \(\operatorname{ord}_k\) for \(B(H)\) and \(\operatorname{ord}_l\) for
\(B(G)\). The root subgroups of \(H\) with respect to the torus above are
the Weil restrictions of the root subgroups of \(G\), so
\(U^H_a(k) = U^G_a(l)\). The filtration of \(B(H)\) on this group is
measured by \(\omega = \operatorname{ord}_l / e\), and that of \(B(G)\) by
\(\operatorname{ord}_l\), where `IsRamificationIndex k l e` says
\(\operatorname{ord}_l = e \cdot \operatorname{ord}_k\) on \(k^\times\). So
the point of \(A(S)\) with root values \(\alpha(x)\) for \(B(H)\) corresponds
to the point with root values \(e\,\alpha(x)\) for \(B(G)\). This scales the
linear part by \(e\).

## The statement

`WeilRestrictionBuildingStatement` is KP Proposition 9.11.1(1) in this
normalization. Its hypotheses are:

- \(\mathfrak B\) valid and satisfying
  `KPBuildingAssignment.SatisfiesUnramifiedDescent` (module
  `BuildingDescent`), because KP's proof computes \(B(H)\) and \(B(G)\) by
  unramified descent;
- \(k\) a nonarchimedean local field and \(l\) a field with an arbitrary
  structure of nonarchimedean local field, finite and Galois over \(k\) as in
  KP §9.11, with `IsValuationExtension k l` (module `GaloisAction`);
- a natural number \(e\) with `IsRamificationIndex k l e`, the ramification
  index \(e(l/k)\);
- \(G\) connected reductive over \(l\).

The conclusion is that there is a bijection \(\Phi : B(H) \to B(G)\) such that

- \(\Phi\) is an isomorphism of buildings with
  \(\Phi(h \cdot y) = \bar h \cdot \Phi(y)\), where
  \(\bar h \in G(l)\) is the image of \(h \in H(k)\) under
  `weilRationalPointsEquiv k l G`
  (`ValuationBuildingData.IsEquivariantBuildingIso`); and
- \(\Phi\) satisfies `HasWeilApartmentComparison` with factor \(e\).

## How KP prove it

Let \(k'\) be the maximal unramified subextension of \(l/k\), \(K\) a maximal
unramified extension of \(k'\), \(\Gamma = \operatorname{Gal}(K/k)\) and
\(\Gamma' = \operatorname{Gal}(K/k')\). Put \(L = K \otimes_{k'} l\), the
maximal unramified extension of \(l\), and \(L' = K \otimes_k l\). Then
\(H_K = R_{L'/K}(G_{L'})\). The induction formula of §7.9.1 gives a
\(H(K)\)-equivariant identification of \(\Gamma\)-sets
\(B(H_K) = \operatorname{Ind}_{\Gamma'}^{\Gamma} B(G_L)\). Taking
\(\Gamma\)-fixed points and using unramified descent on both sides gives
\(B(H) = B(H_K)^\Gamma = B(G_L)^{\Gamma'} = B(G)\). The same argument on
apartments identifies \(A(S, H)\) with \(A(S, G)\) for the tori matched
above, equivariantly for \(N_H(S)(k) = N_G(S)(l)\).

## Fixed points of a group of automorphisms

Let \(H\) be a group scheme over a scheme \(S\) and \(\Theta\) a group.
An action of \(\Theta\) on \(H\) by automorphisms of group schemes over
\(S\) is a homomorphism \(\theta : \Theta \to \operatorname{Aut} H\). In
Mathlib's group `Aut H` the product \(x y\) is the composite "first \(y\),
then \(x\)", so \(\theta(s t) = \theta(s) \circ \theta(t)\).

`IsFixedPointRepresentation θ c` says that a homomorphism of group schemes
\(c : C \to H\) represents the fixed points \(H^\Theta\):

- the morphism of schemes underlying \(c\) is a monomorphism over \(S\);
- for every scheme \(T\) over \(S\) and every \(T\)-point
  \(h : T \to H\), \(h\) factors through \(c\) if and only if
  \(\theta(t) \circ h = h\) for every \(t \in \Theta\).

So \(c\) identifies \(C(T)\) with the subgroup \(H(T)^\Theta\) of
\(H(T)\), naturally in \(T\), and \(C\) is the fixed-point group scheme
\(H^\Theta\) of KP Chapter 12. For example, the proof of KP Theorem 12.9.2
(printed p.464, PDF p.495) uses \(H_K^\Theta = G_K\) for
\(H = R_{l/k'}(G_l)\).

`locallyOfFiniteType_baseChanged` proves that the base change \(G_l\)
(`GaloisPointComparison.baseChanged k l G`) of a group \(G\) locally of
finite type over \(k\) is locally of finite type over \(l\), since being
locally of finite type is stable under pullback. Together with
`isAffineHom_baseChanged` (module `GaloisAction`), this makes
`weilRestriction k l (baseChanged k l G)` available for affine \(G\).

## Galois fixed points of \(R_{l/k}(G_l)\)

`WeilRestrictionGaloisFixedPointsStatement` asserts: let \(l/k\) be a finite
Galois extension of fields and \(G\) an affine group scheme over \(k\),
locally of finite type. Then there are

- an action \(\theta : \operatorname{Gal}(l/k) \to
  \operatorname{Aut} R_{l/k}(G_l)\) by automorphisms of group schemes over
  \(k\), and
- a homomorphism \(c : G \to R_{l/k}(G_l)\) of group schemes over \(k\),

such that

- \(c\) represents the fixed points of \(\theta\)
  (`IsFixedPointRepresentation θ c`);
- on \(k\)-points, \(\theta(\sigma)\) is the conjugation of coefficients by
  \(\sigma\): under `weilRationalPointsEquiv k l (baseChanged k l G)`,
  \(R_{l/k}(G_l)(k) \cong G_l(l)\), it becomes
  `rationalConjugate k l G σ`;
- on \(k\)-points, \(c\) is the inclusion \(G(k) \to G(l)\)
  (`rationalExtend k l G`).

The module states this and does not prove it.

Why it holds. For a scheme \(T\) over \(k\) write
\(T_l = T \times_k \operatorname{Spec} l\). Then
\(R_{l/k}(G_l)(T) = G_l(T_l) = \operatorname{Hom}_k(T_l, G)\). The group
\(\operatorname{Gal}(l/k)\) acts on \(T_l\) through the factor
\(\operatorname{Spec} l\), and \(\theta(\sigma)\) is composition with the
action of \(\sigma\) on \(T_l\). This is natural in \(T\), so by the Yoneda
lemma it is an automorphism of the group scheme \(R_{l/k}(G_l)\) over \(k\).
The homomorphism \(c\) is the unit of the adjunction between base change and
Weil restriction: it sends \(x : T \to G\) to \(x \circ p\), where
\(p : T_l \to T\) is the projection. For affine \(T = \operatorname{Spec} B\)
and affine \(G = \operatorname{Spec} A\), a \(k\)-morphism \(T_l \to G\)
is a \(k\)-algebra map \(A \to B \otimes_k l\). It is fixed by the Galois
group exactly when its image lies in \((B \otimes_k l)^{\operatorname{Gal}(l/k)}
= B\), by Galois descent for vector spaces, that is, when it factors through
\(c\). For general \(T\) the factorization is unique and so glues over an
affine open cover. The map \(c\) is a monomorphism because \(p\) is
faithfully flat, hence an epimorphism of schemes. Taking \(T = \operatorname{Spec} k\)
gives the descriptions on \(k\)-points.

The Library proves these facts on affine test schemes for its model
`AffineWeil.unitBaseChange k l G` of \(G_l\):
`AffineWeil.unitGaloisAction` is the action,
`AffineWeil.unitGaloisAction_groundPoints` describes it as coefficient
conjugation, and `AffineWeil.mem_range_unit_iff_galois_fixed` identifies the
image of the unit with the Galois-fixed points (all in
`Langlands.GroupScheme.AffineWeilUnitGalois`). The statement here is about
`baseChanged k l G` and about test schemes that need not be affine.

## Role in tame descent

In the proof of KP Theorem 12.9.2 (printed p.464, PDF p.495), \(k'\) is the
maximal unramified subextension of \(l/k\) and
\(\Theta = \operatorname{Gal}(l/k')\). KP put \(H = R_{l/k'}(G_l)\), note
that \(B(H) = B(G_l)\), and apply Theorem 12.7.1 to \(\Theta\) acting on
\(H_K = R_{L/K}(G_L)\), whose fixed points are \(G_K\). The module
`BuildingDescent` states the totally ramified extension \(l/k'\) as a separate
case. For it, this module supplies the identification of \(B(H)\) with
\(B(G_l)\) and the description of \(G\) as the fixed points of \(\Theta\)
on the Weil restriction.
