# The Galois-equivariant centralizer Moy–Prasad isomorphism over `F^ur`

This module belongs to the Library's Kaletha–Prasad Bruhat–Tits development
(Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, 2023, cited as KP). It
contains one statement, `MinimalCongruentCentralizerUnramifiedIsomorphismStatement`,
and no proofs.

## Setting

`F` is a nonarchimedean local field, `K = inertiaFixedField F` its maximal
unramified extension inside a separable closure, `𝒪_K = fixedFieldIntegers F`
the integers of `K`, `G` an affine group scheme over `F` and
`P : ParahoricBuildingData G` a parahoric building datum. `Z = P.centralizer.Z`
is the centralizer `Z_G(S)` of the maximal split torus `S` of `P`, and `Z_K` its
base change `baseChanged F K Z`.

The statement uses the following objects that the Library already defines.

- `L = P.centralizerUnramifiedApartmentLift.2` (module
  `Langlands.Geometry.Building.KPMinimalCongruentCentralizer`) is the chosen
  apartment lift of the building of `Z`: a building datum `L.buildingData` of
  `Z_K` together with a map `L.e` from the apartment of `Z` into its
  apartment. The point `x₀ = L.e P.centralizerBuildingPoint` is the image of
  `P.centralizerBuildingPoint`, the point of the apartment of `Z` that
  represents the unique point of its reduced building. By the field `L.fixed`
  of the lift, `x₀` is fixed by the action of `Aut(K/F)` on the apartment of
  `L.buildingData`.
- `Z(K)_{x₀,t}` is
  `L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus x₀ t`, the
  Moy–Prasad group of `Z_K` at `x₀` for the minimal congruent torus filtration.
  Its inverse image in `Z(F)` is `P.minimalCongruentCentralizerPoints t`, the
  group `Z(F)_t` of KP §9.8.
- `hZ : CentralizerModelStatement` (module
  `Langlands.Geometry.Building.KPMoyPrasadModelStatements`) is the statement of
  KP §13.3.3 that a smooth model `𝒵_t` of `Z` over `𝒪_F` exists, and
  `P.centralizerModel hZ t` (module
  `Langlands.Geometry.Building.KPMoyPrasadLieLattices`) is the model chosen
  from it. By `centralizerModel_unramifiedIntegralPoints`, the integral points
  of its base change `(P.centralizerModel hZ t).baseChangeUnramified` to `𝒪_K`
  are `Z(K)_{x₀,t}`.
- `𝔷(K)_t` is the Lie lattice
  `(P.centralizerModel hZ t).baseChangeUnramified.lieLattice`, an
  `𝒪_K`-lattice in `GenericLie 𝒪_K Z_K`, the Lie algebra of `Z_K`.
- `MoyPrasadAlternative F G r s` (module
  `Langlands.Geometry.Building.KPMoyPrasadIsomorphismStatement`) is the
  disjunction of the three conditions that KP §13.5 imposes before
  Theorem 13.5.1 (printed p. 474):
  1. the maximally split maximal torus of `G_K` is weakly induced and `s ≤ 2r`;
  2. `r = r₀ + n` with `0 ≤ r₀ < 1` and `n` a positive integer, and
     `s ≤ r₀ + 2n`;
  3. `s ≤ 2r ≤ r + 1`.

An element `σ` of `Aut(K/F)` acts on `Z(K)` by
`rationalConjugate F K Z σ` (module `Langlands.GroupScheme.GaloisPointRational`)
and semilinearly on the Lie algebra of `Z_K` by
`Lie.baseChangeGaloisEquiv F K Z σ` (module
`Langlands.GroupScheme.Lie.WeightSupportGalois`), transported to
`GenericLie 𝒪_K Z_K` through `GenericLie.equiv`. The statement names the second
action `conjLie σ`.

## The statement

`MinimalCongruentCentralizerUnramifiedIsomorphismStatement` says: for every
`F`, `G`, `P` and `hZ` as above, and every `0 < r ≤ s` with
`MoyPrasadAlternative F G r s`, there is a homomorphism

`φ : Z(K)_{x₀,r} → 𝔷(K)_r / 𝔷(K)_s`

that is surjective, has kernel `Z(K)_{x₀,s}`, and commutes with `Aut(K/F)` in
the following sense: for every `σ`, every `g ∈ Z(K)_{x₀,r}` and every
`X ∈ 𝔷(K)_r` with `φ(g)` the class of `X`, the element `σ(g)` lies in
`Z(K)_{x₀,r}`, `conjLie σ X` lies in `𝔷(K)_r`, and `φ(σ(g))` is the class of
`conjLie σ X`.

The quotient `𝔷(K)_r / 𝔷(K)_s` is written as the quotient of `𝔷(K)_r` by the
subgroup `𝔷(K)_s ∩ 𝔷(K)_r`, and the group structure on it is turned
multiplicative. The equivariance is stated for elements `g` and `X` already
known to correspond, so that the membership of `σ(g)` and of `conjLie σ X`
appears as a conclusion and not as a hypothesis. Since `φ` and the quotient map
`𝔷(K)_r → 𝔷(K)_r / 𝔷(K)_s` are surjective, every `g ∈ Z(K)_{x₀,r}` and every
`X ∈ 𝔷(K)_r` belong to such a pair, so the statement contains the stability of
`Z(K)_{x₀,r}` under `rationalConjugate` and of `𝔷(K)_r` under `conjLie`.
Since `GenericLie.equiv` is the identity linear equivalence, `conjLie σ X` is
`Lie.baseChangeGaloisEquiv F K Z σ X`.

The alternatives are those of `G`, as in
`MinimalCongruentCentralizerIsomorphismStatement`. A maximally split maximal
torus of `Z_K` is also one of `G_K`: a maximal split torus of `Z_K` contains
`S_K`, every split torus of `G_K` containing it centralizes `S_K` and so lies
in `Z_K`, and its centralizer in `G_K` lies in `Z_K`. So alternative (1) for
`G` gives the same condition for `Z`.

## Relation to KP's proof

This is the isomorphism that the proof of KP Theorem 13.5.1 (1) under
conditions (1) or (3) constructs over `K` (printed pp. 475–476), applied to the
group `Z` in place of `G`, at the point `x₀`. Over `K` the group `Z_K` is
quasi-split; for a maximally split maximal torus `T` of `Z_K` whose apartment
contains `x₀`, the group `Z(K)_{x₀,r}` is generated by `T(K)_r` and the root
groups `U_{a,x₀,r}` for the roots `a` of `T` in `Z_K`. The proof combines the
isomorphisms of Proposition A.5.19 on the root groups with the torus
isomorphism of Proposition B.6.9 under (1) or Proposition B.10.17 under (3),
and states that the resulting isomorphism over `K` is
`Gal(K/F)`-equivariant (printed p. 476). Under condition (2) KP apply
Proposition A.5.19 directly over `F`, to the model at depth `r₀`. The same
construction for the base change of that model to `𝒪_K` gives the
isomorphism over `K`; since the construction of Proposition A.5.19 is
compatible with base change and the models `𝒵_t` are defined over `𝒪_F`, it
commutes with `Aut(K/F)`. This last step is not printed in KP.

KP then descends the isomorphism to `F` (printed p. 476): the fixed points of
`Gal(K/F)` on `Z(K)_{x₀,r} / Z(K)_{x₀,s}` and on `𝔷(K)_r / 𝔷(K)_s` are
`Z(F)_r / Z(F)_s` and `𝔷_r / 𝔷_s`, by the vanishing of
`H¹(Gal(K/F), Z(K)_{x₀,s})` and of its Lie analogue. KP Lemma 8.1.4 reduces
the first vanishing to that of `H¹` with coefficients in the residue-field
points of the special fibre of the model at depth `s`. That special fibre is
smooth and connected because the model is smooth with connected fibres (KP
Theorem 8.5.2), and since `s > 0` it is unipotent by KP Corollary 8.5.12 (2)
(the case `f(0) > 0`), printed pp. 316–317. As the residue field is perfect,
KP Lemma 2.4.2 then gives the vanishing. The printed proof
cites Theorem 8.5.14 at this step; that theorem assumes `f(0) = 0` and does not
apply to the constant function `s`. The resulting statement over `F`
is `MinimalCongruentCentralizerIsomorphismStatement` (module
`Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadIsomorphism`). This
module states the isomorphism over `K` and proves neither it nor the descent.

The torus case over `K`, with the same form of Galois equivariance, is the
statement `MinimalCongruentMoyPrasadGaloisStatement` (module
`Langlands.Geometry.Building.TorusFiltration.MoyPrasadStatements`).
