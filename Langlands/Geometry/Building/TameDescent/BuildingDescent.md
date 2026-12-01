# Tamely ramified descent of the building

This module states Kaletha–Prasad's tamely ramified descent of the reduced
building, KP Theorem 12.9.2, in a KP building assignment, together with its two
extreme cases: finite unramified extensions and totally, tamely ramified
extensions. The proof of the theorem in KP passes through these two cases. The
module contains definitions and statements only and proves none of them.

Source: Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), cited as
KP: §12.9.1 and Theorem 12.9.2 (printed pp.463–464, PDF pp.494–495), Remark
12.7.2 (printed p.459, PDF p.490), and §4.2 for metrics (printed pp.168–175,
PDF pp.199–206). It is read together with the authors' *Corrections and
additions* (version of 1 November 2024). For Chapter 12 (corrections, PDF
pp.47–48) they replace Proposition 12.4.1 and its proof, and they replace the
first sentence of Proposition 12.4.2. They also replace the facet argument at
the top of printed p.459 in the proof of Theorem 12.7.1, which KP's proof of
Theorem 12.9.2 uses. They do not change the statements of Theorem 12.7.1,
Remark 12.7.2 or Theorem 12.9.2. For §4.2 (corrections, PDF p.28) they add
"which is \(G\)-invariant" to the statement of Proposition 4.2.1 and replace
two steps of its proof. The metric discussion below uses that corrected
statement.

KP states the theorem as "the Bruhat–Tits building of \(G(k)\) has a natural
identification with \(B(G_l)^{\operatorname{Gal}(l/k)}\) as a metric space".
The statement here spells this out as an injective equivariant map onto the
fixed points, with explicit clauses for apartments and metrics.

## Hypotheses

The statements quantify over the following data.

- A KP building assignment \(\mathfrak B\) (`KPBuildingAssignment`) that is
  valid (`KPBuildingAssignment.IsValid`) and satisfies
  `KPBuildingAssignment.SatisfiesUnramifiedDescent`. This predicate, defined
  here, says that the datum of every connected reductive group over every
  nonarchimedean local field satisfies
  `KPBuildingDatum.SatisfiesUnramifiedDescent` (KP Axiom 4.1.27, with UR 3 in
  its set-equality form). The Library statement
  `BruhatTitsCompletionCertificateStatement` asserts the existence of a valid
  assignment with exactly this property, and the Library theorem
  `bruhatTitsCompletionCertificate` proves it.
- A nonarchimedean local field \(F\), and a field \(l\) with an arbitrary
  structure of nonarchimedean local field, an \(F\)-algebra structure making
  \(l/F\) finite and Galois, and `IsValuationExtension F l` (the valuation of
  \(l\) restricts to that of \(F\)). The module
  `Langlands.Geometry.Building.TameDescent.GaloisAction` defines
  `IsValuationExtension` and states, as
  `FiniteExtensionLocalFieldAgreementStatement`, that such a structure is the
  spectral structure of `Langlands.LocalField.FiniteExtension`.
- A natural number \(e\) with `IsRamificationIndex F l e`:
  \(\operatorname{ord}_l(t) = e \cdot \operatorname{ord}_F(t)\) for all
  \(t \in F^\times\). Here \(\operatorname{ord}_F\) is `localFieldOrder F`,
  the normalized valuation with \(\operatorname{ord}_F(F^\times) = \mathbb Z\),
  and likewise for \(l\). Exactly one \(e\) satisfies this: the restriction of
  \(\operatorname{ord}_l\) to \(F^\times\) is a valuation equivalent to
  \(\operatorname{ord}_F\), hence equal to
  \(\operatorname{ord}_l(\pi_F) \cdot \operatorname{ord}_F\) for a uniformizer
  \(\pi_F\). This number is the ramification index
  \(e(l/F) = [\omega(l^\times) : \omega(F^\times)]\) of KP §12.9.1, for any
  valuation \(\omega\) of \(l\) extending one of \(F\).
- Tameness: `¬ ringChar 𝓀[F] ∣ e`, where `𝓀[F]` is the residue field of \(F\),
  of characteristic \(p\). No condition is placed on the residue degree of
  \(l/F\).
- A connected reductive group \(G\) over \(F\), with \(B(G)\) =
  `𝔅.building F G hG` and \(B(G_l)\) = `𝔅.baseChangeBuilding F l G hG`, the
  reduced buildings that \(\mathfrak B\) assigns to \(G\) over \(F\) and to
  \(G_l\) over \(l\).
- A group homomorphism
  \(\rho : \operatorname{Gal}(l/F) \to \operatorname{Perm} B(G_l)\) with
  `𝔅.IsGaloisBuildingAction F l G hG ρ` (module `GaloisAction`): each
  \(\rho(\sigma)\) is an isomorphism of buildings and
  \(\rho(\sigma)(g \cdot y) = \sigma(g) \cdot \rho(\sigma)(y)\) for
  \(g \in G(l)\). The module `GaloisAction` states that such a \(\rho\) exists
  (`GaloisBuildingActionStatement`) and that it is unique
  (`GaloisBuildingActionUniquenessStatement`). Quantifying over every such
  \(\rho\) makes the statement independent of how \(\rho\) is constructed.

## The descent map

`KPBuildingAssignment.IsTameDescentEmbedding 𝔅 F l G hG e ρ emb` says that the
map \(\iota\) = `emb` \(: B(G) \to B(G_l)\) has the following properties.

- `injective`: \(\iota\) is injective.
- `equivariant`: \(\iota(g \cdot x) = g \cdot \iota(x)\) for \(g \in G(F)\),
  where \(G(F) \to G(l)\) is `rationalExtend F l G`.
- `range_eq`: the image of \(\iota\) is the set of points of \(B(G_l)\) fixed
  by every \(\rho(\sigma)\).
- `apartments`: the apartment clause
  `KPBuildingAssignment.HasTameApartmentComparison 𝔅 F l G hG e emb`.
- `metric`: the metric clause
  `KPBuildingAssignment.HasTameMetricComparison 𝔅 F l G hG ρ emb`.

### Apartments

Write \(B\) for the building data of \(G\) over \(F\) and \(C\) for those of
\(G_l\) over \(l\), with maximal split tori \(i_B : S \to G\) and
\(i_C : S_C \to G_l\). Every maximal \(F\)-split torus of \(G\) is
\(g S g^{-1}\) for some \(g \in G(F)\) (Library theorem
`maximalSplitTorusConjugacy`). Its apartment in \(B(G)\) is the image of the
chart \(x \mapsto g \cdot x\) of \(A(S)\)
(`ValuationBuildingData.translatedApartmentMap`). The same holds for \(G_l\)
and \(S_C\). The clause therefore runs over charts: for every
\(g \in G(F)\) there are

- \(h \in G_l(l)\) and a homomorphism of tori \(f : S_l \to S_C\) with
  \(\operatorname{Int}(h) \circ i_C \circ f = \operatorname{Int}(g) \circ
  (i_B)_l\). Thus \(T := h S_C h^{-1}\) is a maximal \(l\)-split torus of
  \(G_l\) that contains \((g S g^{-1})_l\), and \(f\) is the inclusion
  \((g S g^{-1})_l \subseteq T\) read through the two conjugations;
- an affine map \(a : A(S) \to A(S_C)\) with
  \(\iota(g \cdot x) = h \cdot a(x)\), so that \(\iota\) maps the apartment of
  \(g S g^{-1}\) into the apartment of \(T\) by an affine map;
- whose linear part is \(e\) times the map induced by \(f\) on real
  cocharacters. \(A(S)\) is an affine space over \(V(S)/V(S)^{\Phi}\), where
  \(V(S) = X_*(S) \otimes \mathbb R\) and \(V(S)^{\Phi}\) =
  `rootAnnihilator` is the subspace annihilated by the roots. The equation is
  \(\vec a \circ q_B = e \cdot q_C \circ f_* \circ \beta\), where \(q_B, q_C\)
  are the quotient maps, \(\beta : V(S) \cong V(S_l)\) is
  `splitCocharacterBaseChange` and \(f_*\) = `cocharacterMapReal f`.

Since \(q_B\) is surjective, the equation determines \(\vec a\). It is
consistent because a cocharacter of \(S\) annihilated by all roots is central in
\(G\), so its image under \(f\) is annihilated by all roots of \(S_C\).

**The factor \(e\).** KP §12.9.1 denotes the unique extension of the
valuation \(\omega\) of \(k\) to every algebraic extension again by
\(\omega\), so one valuation serves for \(B(G)\) and for \(B(G_l)\). With
this convention \(A(S) \subseteq A(T)\) and the linear part is the inclusion of
cocharacter spaces. The Library's building data use the normalized valuation of
each field: `ValuationBuildingData.apartment` is a
`KPApartmentData i (localFieldOrder F)`. On \(F\) one has
\(\operatorname{ord}_l = e \cdot \operatorname{ord}_F\). So the root-group
condition \(\operatorname{ord}_F(u) \ge r - a(x)\) at a point \(x\) of
\(A(S)\), for \(u \in F\), reads
\(\operatorname{ord}_l(u) \ge e r - e\,a(x)\). The point with root values
\(a(x)\) for \(\operatorname{ord}_F\) is the point with root values
\(e\,a(x)\) for \(\operatorname{ord}_l\). This scales the linear part by
\(e\).

### Metrics

`ValuationBuildingData.MetricRealization` is a metric on the reduced building
that is complete and non-positively curved, for which \(G(F)\) acts by
isometries, and whose orbit maps are continuous. The clause
`HasTameMetricComparison` says:

- there is a metric realization of \(B(G_l)\) for which every
  \(\rho(\sigma)\) is an isometry;
- for every such realization \(R\) there is a metric realization \(R'\) of
  \(B(G)\) with \(d_{R'}(x, y) = d_R(\iota x, \iota y)\) for all
  \(x, y \in B(G)\).

This spells out "as a metric space" in KP Theorem 12.9.2. KP's proof
(printed p.464, PDF p.495) takes the equality \(B(H_K)^\Theta = B(G_K)\) of
metric spaces from Theorem 12.7.1. Remark 12.7.2 (printed p.459, PDF p.490)
explains that equality: the metric on \(B(H)^\Theta\) is equivariant and
Euclidean on apartments, and any two such metrics on \(B(G)\) differ by
rescaling on the simple factors, so the metric of \(B(G)\) can be chosen to
make the bijection an isometry. The clause above has the same form: the
metric of \(B(G)\) is chosen after the metric of \(B(G_l)\).

Why it holds. For existence, KP §4.2 (Proposition 4.2.1, printed p.168,
PDF p.199) builds a metric from a Weyl-invariant Euclidean metric on the
cocharacter space. Taking one that is invariant under all automorphisms of the
root system (a finite group, so averaging works), each \(\rho(\sigma)\) acts on
apartments by affine maps preserving it, and is an isometry. For the
pullback: in a complete non-positively curved space, midpoints are unique, so
the fixed-point set of a group of isometries is closed and convex. With the
restricted metric it is again complete and non-positively curved. \(G(F)\)
acts isometrically because \(\iota\) is equivariant and \(G(F) \subseteq G(l)\)
acts isometrically. The orbit maps are continuous because \(G(F) \to G(l)\) is
continuous.

## Statements

- `TameBuildingDescentStatement` is KP Theorem 12.9.2. Under the hypotheses
  above, there is a map \(\iota\) with
  `IsTameDescentEmbedding 𝔅 F l G hG e ρ ι`.
- `UnramifiedFiniteBuildingDescentStatement` is the case \(e = 1\), a finite
  unramified Galois extension. This is unramified descent (KP Axiom 4.1.27,
  §9.2.1) for a finite unramified extension in place of the maximal one.
- `TotallyRamifiedTameBuildingDescentStatement` is the case
  \(e = [l : F]\) (`Module.finrank F l`) with \(p \nmid [l : F]\): a totally
  and tamely ramified Galois extension.

## How KP prove the theorem

Let \(k'\) be the maximal unramified subextension of \(l/F\),
\(\Theta = \operatorname{Gal}(l/k')\), and \(H = R_{l/k'}(G_l)\). Then
\(H(k') = G(l)\), so \(B(H) = B(G_l)\). Over the maximal unramified extension
\(K\) of \(k'\), \(H_K = R_{L/K}(G_L)\) with \(L = K \otimes_{k'} l\), and
\(\Theta\) acts on \(H_K\) with \((H_K)^\Theta = G_K\). Theorem 12.7.1 (finite
groups of automorphisms of order prime to \(p\), Prasad–Yu) gives
\(B(H_K)^\Theta = B(G_K)\). Unramified descent on both sides then gives
\(B(G_l)^\Theta = B(G_{k'})\). A final unramified descent along \(k'/F\) gives
\(B(G_l)^{\operatorname{Gal}(l/F)} = B(G)\).

In the form stated here, the totally ramified case applies to \(l/k'\), where
\(e(l/k') = [l : k'] = e\), and the unramified case applies to \(k'/F\).
Composing the two maps gives the factor \(e \cdot 1 = e\). The uniqueness of
Galois actions identifies the restriction of \(\rho\) to \(\Theta\), and the
action of \(\operatorname{Gal}(k'/F)\) on \(B(G_{k'})\), with the actions the
two cases use.
