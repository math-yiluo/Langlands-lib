# Proof of KP 9.4.5 and Lemma 9.4.6: the root models `𝒰_ψ`

Module `Langlands.Geometry.Building.KPAffineRootGroupModelProof`.
All declarations are at an arbitrary universe `u`.

## Statement

`affineRootGroupModel : AffineRootGroupModelStatement` (module `KPMoyPrasadModelStatements`).
Let `F` be a nonarchimedean local field with maximal unramified extension
`K = UnramifiedClosure F`, `G` a group scheme over `F` with affine structure map and
`P : ParahoricBuildingData G` satisfying the apartment axioms. Let `ψ` be an affine root of `P`
whose derivative is the relative root `α` (`ψ.1.linear = rootForm P.i α`), and let `j : U ⟶ G`
represent the root subgroup functor of `α`. There is a model `M` of `U` over `𝒪[F]` which is
smooth, has geometrically connected fibres, and satisfies:

- for every special torus `t`, apartment lift `L : t.ApartmentLift` and point `z` of the
  apartment of `P` with `ψ z = 0`, the image of the points of `M` over the integers of `K` in
  `G(K)` is `j_K(U(K)) ∩ G(K)^1 ∩ G(K)_{L.e z}`, the last two factors being
  `L.buildingData.oneStabilizer` of the point `L.e z`;
- the image of `M(𝒪[F])` in `G(F)` is `U_ψ = P.affineRootGroup α ψ`.

The hypothesis `P.SatisfiesApartmentAxioms` is not used.

## Auxiliary statements

- `range_rationalPoints_map_eq_rootGroupPoints`: over any field `k`, if `q : U → G` represents
  the root subgroup functor of `a` for `i : S → G`, the image of `U(k)` in `G(k)` is
  `rootGroupPoints i a`.

In namespace `ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift`, for a lift `L` of
a special torus `t`, a relative root `a`, and `q : U → G` representing the root subgroup functor
of `a`:

- `exists_rootGroupModel`: for every point `y` of the apartment of `P` there is a smooth model
  `M` of `U` over `𝒪[F]` with geometrically connected fibres such that a point `x ∈ U(K)` lies
  in the image of the points of `M` over the integers of `K` iff `q_K(x)` lies in
  `G(K)^1 ∩ G(K)_{L.e y}`.
- `range_baseChange_eq_rootGroupPoints`: the image of `U(K)` in `G(K)` is the root group of
  `a_K` for the torus `S_K → T_K → G_K` of any special torus `t`.

For the last two, fix a lift `L₀` (of `t₀`), a point `y₀` and a model `M` of `U` over `𝒪[F]`
whose points over the integers of `K` are described at `L₀.e y₀` as in `exists_rootGroupModel`
(hypothesis `hM`):

- `map_baseChangeUnramified_integralPoints_eq`: for every lift `L` and every `v ∈ V(S)` with
  `a(v) = 0`, the image of the points of `M` over the integers of `K` in `G(K)` is
  `q_K(U(K)) ∩ G(K)^1 ∩ G(K)_{L.e (v + y₀)}`. Here `v + y₀` is the translate of `y₀` by the
  class of `v` in `TranslationSpace P.i`, the quotient of `V(S)` by the common kernel of the
  relative roots, under which the apartment of `P` is an affine space.
- `map_integralPoints_eq_filtration`: the image of `M(𝒪[F])` in `G(F)` is the filtration
  `U_{a,y₀,0}` (`P.filtration y₀ a 0`).

## Implemented proof

- `range_rationalPoints_map_eq_rootGroupPoints` unfolds `IsRepresentedBy`: the root subgroup at
  the point `Spec k → Spec k` is the image of `q` on `k`-points.
- `exists_rootGroupModel`. `recoveredFixedPointModels`, applied to the apartment class of `L`
  and the `Aut(K/F)`-fixed point `L.e y`, gives a model `B.lower.full` of `G` over `𝒪[F]` whose
  base change to the integers of `K` is isomorphic (`B.recovery`) to a model `B.upper.full` of
  `G_K` with `B.upper.full.integralPoints = G(K)^1 ∩ G(K)_{L.e y}` (`B.full_integralPoints`
  with `pointwiseFixer_singleton`). `lowerApartmentTorus` extends `S` to a closed split torus of
  the neutral component of `B.lower` and `toFullIntegralSplitTorusData` maps it into
  `B.lower.full`. `exists_model_of_rootRepresentative` then gives the root model `M` of `α`
  relative to this torus: smooth, with geometrically connected fibres, and with a closed
  immersion `φ : M → B.lower.full` over `q`. Membership of `x` in the integral points of the
  base change of `M` is integrality of its coordinates
  (`mem_baseChangeUnramified_integralPoints_iff`), which by
  `hasIntegralCoordinates_iff_map_mem_baseChangeUnramified` (closedness of `φ`) is membership of
  `q_K(x)` in the integral points of the base change of `B.lower.full`, that is
  (`full_integralPoints_eq`) in `G(K)^1 ∩ G(K)_{L.e y}`.
- `range_baseChange_eq_rootGroupPoints`: `rootSubgroup_isRepresentedBy_baseChange` shows that
  `q_K` represents the root subgroup functor of `a_K` for the base change of `P.i`, which equals
  `S_K → T_K → G_K` by `fieldFactorization`; then apply the first auxiliary statement over `K`.
- `map_baseChangeUnramified_integralPoints_eq`: by `hM` the image is
  `q_K(U(K)) ∩ oneStabilizer (L₀.e y₀)`. Writing `q_K(U(K))` as root groups with the tori of
  `t₀` and of `t`, `rootGroupPoints_inf_oneStabilizer_eq_of_eval_eq_zero` (module
  `KPRootGroupLiftIndependence`) replaces `L₀.e y₀` by `L.e (v + y₀)`.
- `map_integralPoints_eq_filtration`: `IntegralModel.integralPoints_eq_comap_baseChangeUnramified`
  writes `M(𝒪[F])` as the preimage of the points over the integers of `K` under
  `U(F) → U(K)`, and `filtration_zero_eq_comap` writes `U_{a,y₀,0}` as the preimage in `G(F)` of
  `U_{a_K}(K) ∩ oneStabilizer (L₀.e y₀)`. Extension of scalars commutes with `q`
  (`rationalExtend_map`), and every element of `U_{a,y₀,0}` lies in the image of `U(F)`
  (`filtration_le_rootGroup` and the first auxiliary statement), so `hM` identifies the two
  sides.
- `affineRootGroupModel`. `exists_unramifiedApartmentLift` (with `specialTorusExistence` and
  `unramifiedValuationDescent`) gives a lift `L₀`, and `exists_affineRoot_eq_zero` a zero `z₀`
  of `ψ`. `exists_rootGroupModel` at `L₀.e z₀` gives `M`. For a lift `L` and a zero `z` of `ψ`,
  write `z` as the translate of `z₀` by the class of some `v ∈ V(S)` (`exists_mk_vadd_eq`); then `α(v) = ψ(z) - ψ(z₀) = 0`, and
  `map_baseChangeUnramified_integralPoints_eq` gives the first property. The second is
  `map_integralPoints_eq_filtration` together with `U_ψ = U_{α,z₀,ψ(z₀)} = U_{α,z₀,0}`
  (`affineRootGroup_eq_filtration`).

## Relation to the source

Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), 9.4.5 defines `𝒰_ψ` as the
`a`-root group of the Bruhat–Tits model `𝒢^1_z` (whose points over the integers of `K` are the
elements of `G(K)^1` fixing `z`) with respect to the `𝒪`-split torus `𝒮` with generic fibre
`S`, for a point `z` of the vanishing hyperplane of `ψ`. Lemma 9.4.6 shows that `𝒰_ψ` does not
depend on `z` and that `𝒰_ψ(𝒪[F]) = U_ψ`; its proof computes
`𝒰_ψ(𝒪_K) = U_a(K) ∩ G(K)^1_z` and uses Lemma 9.4.2. The proof here follows this construction
at one point `L₀.e z₀`, with the descended full fixer model in the role of `𝒢^1_z` and the
closed split torus from `lowerApartmentTorus` in the role of `𝒮`. Instead of identifying the
models for different `z`, the statement records the group of points over the integers of `K`
at every lift and every zero of `ψ`; its independence of the lift and of the point is
`rootGroupPoints_inf_oneStabilizer_eq_of_eval_eq_zero`.
