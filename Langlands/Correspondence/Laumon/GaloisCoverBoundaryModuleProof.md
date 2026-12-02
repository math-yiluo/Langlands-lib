# The local Galois module of the sheaf attached to a representation through a Galois cover

`Langlands.Henniart.Laumon.galoisCoverBoundaryModule` proves `GaloisCoverBoundaryModuleStatement`
from [`TorsionCyclicGaloisCoverSteps`](TorsionCyclicGaloisCoverSteps.md).

## The statement

The statement concerns the following data:

- `C` is an integral scheme, and `U`, `W` are nonempty opens of `C`;
- `𝔮` is an ideal of the integral closure of `Γ(C, W)` in `K(C)^sep`, the separable closure of
  the function field of `C`;
- `K_𝔮 = placeDecompositionField C W 𝔮` is the fixed field of the stabilizer of `𝔮` in
  `Gal(K(C)^sep / K(C))`;
- `c` is a finite étale Galois cover of `U` with finite group `Q`.

It asserts that there is a group homomorphism `ψ : Gal(K(C)^sep / K_𝔮) →* Q` with the following
property. For every field `Λ` and every representation `N` of `Q` over `Λ`, let `F_N` be the sheaf
`c.associatedModuleFunctorOver Λ` attaches to `N`. Then there is an additive isomorphism `e` from
`torsionBoundaryModule Λ F_N 𝔮` to `N` such that `e (σ · m) = N.ρ (ψ σ) (e m)` for every `σ` and
`m`.

The module `torsionBoundaryModule Λ F_N 𝔮` is the fibre at the Galois point
`Spec K(C)^sep → Spec K_𝔮` of the pullback of `F_N` along
`henselianPoint C U W 𝔮 : Spec K_𝔮 → U`, viewed as an abelian group with its action of
`Gal(K(C)^sep / K_𝔮)`.

The proof uses nothing about `𝔮`, nor about `K_𝔮` beyond the composite
`s : Spec K(C)^sep → Spec K_𝔮 → U`; `𝔮` need not be maximal.

Source: Raynaud 1965, §4, pp. 134–137. The local Galois module of the sheaf attached to a Galois
cover is the representation `N`, restricted along the map from the decomposition group to the
group of the cover.

## Step 1: the decomposition of `W ×_V c.P` along a graph

Let `c` be a Galois cover of a scheme `V` with group `P`, `W` an étale `V`-scheme, and
`f : W → c.P` a morphism over `V`.

- `graphOver` is the graph `W → W ×_V c.P` of `f`.
- `isIso_sigmaDesc_graphOver`: the morphism `∐_{g ∈ P} W → W ×_V c.P` whose `g`-th component is
  the graph followed by `sectionAction W g`, the action of `g` on the second factor, is an
  isomorphism.
  - Proof: base change the isomorphism `∐_{g ∈ P} c.P ≅ c.P ×_V c.P` of the Galois cover along
    `f`. weil-conjectures's `FinitaryPreExtensive.isIso_sigmaDesc_lift_comp` shows that it stays
    an isomorphism. Then compare with `W ×_V c.P` through `pullback.congrHom`.
  - This argument is the first half of weil-conjectures's
    `Scheme.GaloisCover.graphEvaluation_injective`.
- Consequences:
  - every point of `W ×_V c.P` is `g • (w, f w)` for some `g ∈ P` and `w ∈ W`
    (`exists_sectionAction_graphOver_apply_eq`, by surjectivity of an isomorphism);
  - `g` is unique (`eq_of_sectionAction_graphOver_apply_eq`): the coproduct injections have
    disjoint images (`sigmaι_eq_iff`);
  - each translate `g • Γ_f` is open (`isOpen_range_graphOver_sectionAction`): it is the image of
    an open immersion `W → ∐_{g ∈ P} W` followed by an isomorphism.

## Step 2. Uniqueness of the deck transformation between lifts

Let `T` be a scheme.

- `exists_eq_comp_smul`: if `T` has exactly one point, two morphisms `x, y : T → c.P` with
  `y ≫ c.π = x ≫ c.π` satisfy `y = x ≫ c.smul g` for some `g ∈ P`.
  - Proof: the morphism `(y, x) : T → c.P ×_V c.P` composed with the inverse of
    `∐_{g ∈ P} c.P ≅ c.P ×_V c.P` has its single point in one summand `g`.
  - Being an open immersion, that summand's injection lifts the morphism
    (`IsOpenImmersion.lift_fac`).
  - Composing with the two projections gives `y = x ≫ c.smul g`.
- `eq_of_comp_smul_eq`: if `T` is nonempty and `x ≫ c.smul g = x ≫ c.smul h`, then `g = h`.
  - Proof: the two composites `x ≫ ι_g` and `x ≫ ι_h` into `∐_{g ∈ P} c.P` agree, since they
    agree after the isomorphism to `c.P ×_V c.P`.
  - The coproduct injections have disjoint images.
- These adapt weil-conjectures's `Scheme.GaloisCover.exists_fiber_map_smulHom` and
  `eq_of_fiber_map_smulHom_eq`.
- Since `Spec Ω` has exactly one point for a field `Ω`, any two lifts of `Spec Ω → V` to `c.P`
  differ by a unique deck transformation. The action on lifts is simply transitive when
  the set of lifts is nonempty.

## Step 3: stalks by evaluation

Fix a separably closed field `Ω`, a geometric point `s : Spec Ω → V`, and `x : Spec Ω → c.P` with
`x ≫ c.π = s`. Fix a commutative ring `R` and a representation `N` of `P` over `R`.

- For an étale `V`-scheme `W` and a point `v : Spec Ω → W` over `s`, `sectionPoint x hx W v` is the
  point `(v, x) : Spec Ω → W ×_V c.P`.
- `sectionEval` evaluates an equivariant section `z` over `W` at `sectionPoint x hx W v`. Equivariant
  sections are elements of `c.equivariantSectionsOver R N W`, locally constant maps
  `W ×_V c.P → N` with `z (g • p) = N.ρ g (z p)`.
- `sectionEval` is compatible with restriction (`sectionEval_naturality`). It therefore descends to the stalk at `s` of the presheaf
  `c.equivariantModulePresheafOver R N`, which is the colimit over the points `(W, v)`
  (`Point.presheafFiberDesc`). This descended map is `fiberEval`.
- `fiberEval_injective`. Let `z` be a section over `W` with `z (v, x) = 0`.
  - The set `O = {z = 0}` is open in `W ×_V c.P`, since `z` is locally constant. Through
    `O → W → V` it is an étale `V`-scheme `Y`.
  - `sectionPoint x hx W v` factors through `O`. This gives a point `y` of `Y` over `s` mapping to `v`.
  - The projection `O → c.P` is a morphism over `V`, and its graph composed with
    `Y ×_V c.P → W ×_V c.P` is the inclusion of `O`.
  - By Step 1, every point of `Y ×_V c.P` is `g • (o, o)` for some `o ∈ O`. The restriction of `z`
    to `Y` takes the value `N.ρ g (z o) = 0` there.
  - So the restriction is `0`, and the germ of `z` vanishes
    (`Point.toPresheafFiber_eq_iff'`).
- For `fiberEval_surjective`, a section over the étale scheme `c.P` takes the
  prescribed value at `(x, x)`. Equivariance determines its values on the
  translates of the diagonal. [Evaluation on a Galois cover](../../AlgebraicGeometry/GaloisCoverModuleFiber.md)

## Step 4: the action of automorphisms of the geometric point

`fiberEval_presheafFiber_pointSmallEtalePrecompHom`: let `a : Spec Ω → Spec Ω` satisfy `a ≫ s = s`,
and let `g ∈ P` satisfy `a ≫ x ≫ c.smul g = x`.

- `a` induces a morphism of points `pointSmallEtalePrecompHom a` (defined in
  `TorsionBoundaryConjugation`). On germs it sends the germ of `z` at `v` to the germ of `z` at
  `a ≫ v`.
- The statement: `fiberEval` sends the image of a germ `q` under this map to `N.ρ g (fiberEval q)`.
- Proof: `sectionPoint x hx W (a ≫ v) = a ≫ sectionPoint x hx W v ≫ sectionAction W g`. This holds on the
  first factor trivially and on the second factor by the hypothesis on `g`. Then `z` is
  equivariant, and `Spec Ω` has one point.

## Step 5: the theorem

Let `Ω = K(C)^sep`, `L = K_𝔮`, `h = henselianPoint C U W 𝔮`, and
`s = specAlgebraMap L Ω ≫ h`.

- Surjectivity of `c.π` gives an underlying point of `c.P` over the point of `s`.
  Étaleness of `c.π` and separable closedness of `Ω` give a lift
  `x : Spec Ω → c.P` with `x ≫ c.π = s` (Mathlib's
  `Scheme.exists_fac_of_etale_of_isSepClosed`).
- For `σ ∈ Gal(Ω / L)`, write `Spec σ` for `(galoisOverHom σ).left`. Then `Spec σ⁻¹ ≫ s = s`
  (`galoisOverHom_left_comp`), so Step 2 gives a unique `ψ σ ∈ Q` with
  `Spec σ⁻¹ ≫ x = x ≫ c.smul (ψ σ)`.
- `ψ` is a homomorphism, by uniqueness in Step 2:
  - `galoisOverHom 1 = 𝟙` and `c.smul 1 = 𝟙`;
  - `(στ)⁻¹ = τ⁻¹σ⁻¹`, `galoisOverHom (τ⁻¹σ⁻¹) = galoisOverHom τ⁻¹ ≫ galoisOverHom σ⁻¹`, and
    `c.smul (g * g') = c.smul g' ≫ c.smul g`.
- In terms of the left actions `σ · x = Spec σ ≫ x` and `g · x = x ≫ c.smul g`: if
  `σ · x = g_σ · x`, then `ψ σ = g_σ⁻¹`.
- The isomorphism `e` is the composite of three maps:
  1. `galoisFiberUpperStarIso` (from `TorsionBoundaryConjugation`), from
     `torsionBoundaryModule Λ F_N 𝔮` to the stalk of `F_N` at `s`;
  2. the map induced on stalks by the inverse of `associatedModuleFunctorOverObjIso` (from
     `GaloisCoverEquivariantSheaf`), from the stalk of `F_N` to the stalk of the sheaf of
     equivariant sections;
  3. the bijection `fiberEval` of Step 3.
- Intertwining:
  - `galoisFiberUpperStarIso_inv_presheafFiber_galoisOverHom` (from `TorsionBoundaryConjugation`):
    under the first map, `σ` acts on the stalk by the morphism of points
    `pointSmallEtalePrecompHom (Spec σ)`.
  - That morphism commutes with the second map, by naturality of `Point.Hom.presheafFiber`.
  - On the stalk of equivariant sections, Step 4 applies with `a = Spec σ` and `g = ψ σ`:
    `Spec σ ≫ x ≫ c.smul (ψ σ) = Spec σ ≫ Spec σ⁻¹ ≫ x = x`.

## Sources

- M. Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki, exposé 286 (1965), §4, pp. 134–137.
- weil-conjectures (https://github.com/formal-arithmetic-geometry/weil-conjectures), commit
  a25955cde4f85f67bef3149a6efc3efe20c22132:
  - `WeilConjectures/ConstructibleSheaf/TorsorGraphEvaluation.lean` (SHA-256
    `43b5ec1364b0e421a5915a9cd4e9290760daeb1f0a9eef4a4129a27660fb2b5e`, Copyright (c) 2026
    Bin Wu, Apache License 2.0), the proof of `Scheme.GaloisCover.graphEvaluation_injective`, for
    Step 1;
  - `WeilConjectures/AlgebraicGeometry/FundamentalGroup/GaloisCoverConnected.lean` (SHA-256
    `51a5c7a2483e724087c6b63755b1ba041fc1267ca3383a992a9674e431acf52d`, Copyright (c) 2026
    Claude, Apache License 2.0), the proofs of `exists_fiber_map_smulHom` and
    `eq_of_fiber_map_smulHom_eq`, for Step 2.

  The licence is in `licenses/WeilConjectures/LICENSE`. The licence notice at the top of the Lean
  file lists the modifications.
