# An invariant nondegenerate pairing on the rational Tate module: proof

`Langlands.AbelianScheme.Tate.PrimeAdic.invariantRationalPairing` proves exactly
`Langlands.AbelianScheme.Tate.PrimeAdic.InvariantRationalPairingStatement`, from
`Langlands/AbelianScheme/Tate/InvariantRationalPairingStatement.lean`, unchanged and with no
extra hypotheses. The theorem's axioms are the standard `propext`, `Classical.choice` and
`Quot.sound`.

The statement concerns a field `L` containing a primitive `ℓ ^ m`-th root of unity for every
`m`, an abelian scheme `A` over `Spec L`, a geometric point `s : Spec Ω ⟶ Spec L` with `Ω`
algebraically closed, and the rational prime-adic Tate module `Rational A (Over.mk s) ℓ` with
its monodromy representation
`rationalMonodromyRepresentation s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu`. It
asks for a nondegenerate `ℚ_ℓ`-valued bilinear form invariant under that representation. The
form built here is the rational prime-adic Weil pairing along the Mumford polarization of an
ample line bundle, composed with a `ℚ_ℓ`-linear isomorphism from the rational Tate twist of
`Ω` to `ℚ_ℓ`.

## Helper lemmas

The module proves five lemmas used in the main theorem.

### Roots of unity coming from the base

- `Langlands.TateTwist.Geometry.act_comp_baseSection`. Let `Y` be a finite étale object
  over `S` and let `σ : Over.mk (𝟙 S) ⟶ Y` be a section over the whole base. Every element
  `g` of the fundamental group `FundamentalGroup s hfin` fixes the geometric point
  `Over.homMk s _ ≫ σ` of `Y`. The proof applies `act_naturality` (module
  `Langlands.AbelianScheme.Tate.FiniteMonodromy`) to `σ`. This reduces the claim to the
  action of `g` on the point `Over.homMk s _` of the trivial cover `Over.mk (𝟙 S)`.
  That action is the identity, because a morphism `Over.mk s ⟶ Over.mk (𝟙 S)` is determined
  by its underlying morphism, which must be `s`.
- `Langlands.TateTwist.Geometry.levelMonodromy_eq_self_of_isPrimitiveRoot`. Let
  `s : Spec Ω ⟶ Spec L` be a geometric point, and suppose `L` has a primitive `n`-th root of
  unity `ζ`. Then the geometric monodromy `TateTwist.Geometry.levelMonodromy s hfin n g`
  (module `Langlands.AbelianScheme.Tate.TwistFiniteMonodromy`) is the identity on
  `TateTwist.Level Ω n`, for every `g`. The proof has four steps.
  1. The image of `ζ` in `Γ(Spec L, ⊤)` is a primitive root, by
     `IsPrimitiveRoot.map_of_injective`. Through `GroupScheme.mu.pointsEquiv` it gives a
     section `σ : Over.mk (𝟙 S) ⟶ (mu S n).X`.
  2. Let `z₀` be the image of `Over.homMk s _ ≫ σ` under `GroupScheme.mu.levelEquiv`. By
     `TateTwist.Geometry.levelMonodromy_kernel`, the monodromy of `z₀` is the class of
     `act … (Over.homMk s _ ≫ σ)`. So `act_comp_baseSection` shows that `z₀` is fixed.
  3. `GroupScheme.mu.pointsEquiv_naturality` identifies the root of unity `z₀` with the
     image of `ζ` under the composite ring map `L → Ω` given by `s`. A ring map out of a
     field is injective, so `z₀` is a primitive `n`-th root of unity in `Ω`.
  4. By `IsPrimitiveRoot.eq_pow_of_mem_rootsOfUnity`, every `z` is a natural multiple
     `k • z₀` in the additive group `TateTwist.Level Ω n`. The monodromy is additive,
     so it fixes `z`.

### Invariance of the Weil pairing along a homomorphism

The three lemmas below share one hypothesis `htw`: for every `m` and every `g`, the twist
monodromy `TateTwist.Geometry.levelMonodromy s hfin (p ^ m) g` is the identity. They hold over
any quasi-separated base `S` with a chosen dual abelian scheme. That dual is described by
`HasDualScheme`, `DualSchemeGeometry`, a line bundle and an evaluation isomorphism, as in
`dualAbelianSchemeFromEvaluation`.

- `Langlands.AbelianScheme.finiteWeilLevelBilinearMap_levelMonodromy`. Under `htw`, the
  level-`p ^ m` Weil pairing `finiteWeilLevelBilinearMap … (p ^ m) (Over.mk s)` between `A`
  and its dual is invariant when the monodromy `Tate.levelMonodromy` acts on both
  arguments. The proof takes `levelTransport_finiteWeilLevelBilinearMap` (module
  `Langlands.AbelianScheme.Tate.WeilGeometricTransportProof`) with the automorphism
  `g.asIso` of the fiber functor. The lemmas `Tate.levelTransport_aut` and
  `TateTwist.Geometry.levelTransport_aut` (modules
  `Langlands.AbelianScheme.Tate.FiniteTransport` and
  `Langlands.AbelianScheme.Tate.TwistFiniteTransport`) rewrite the transports as
  monodromy. `htw` removes the monodromy on the values. What is left is equality after
  `TateTwist.levelMap` along the isomorphism `Γ(Spec Ω, ⊤) ≅ Ω`, and this map is injective.
- `Langlands.AbelianScheme.primeWeilAlongHomBilinearMap_monodromyMap`. Under `htw`, the
  integral prime-adic Weil pairing along a homomorphism `lam` to the dual,
  `primeWeilAlongHomBilinearMap … (Over.mk s) p lam`, is invariant under
  `Tate.PrimeAdic.monodromyMap` on both arguments. The two sides are compared level by level.
  `Tate.levelMonodromy_map` (module `Langlands.AbelianScheme.Tate.FiniteMonodromy`) moves the
  monodromy past the level map of `lam`. The previous lemma then gives equality at each
  level.
- `Langlands.AbelianScheme.primeRationalWeilAlongHomBilinearMap_rationalMonodromyMap`.
  Under `htw`, the rational pairing `primeRationalWeilAlongHomBilinearMap … (Over.mk s) p lam`
  is invariant under `Tate.PrimeAdic.rationalMonodromyMap` on both arguments. The proof uses
  induction on pure tensors in both arguments. On `a ⊗ₜ x` and `b ⊗ₜ y` it rewrites with
  `rationalMonodromyMap_tmul`, `primeRationalWeilAlongHomBilinearMap_tmul` and
  `monodromy_apply`, then applies the integral lemma.

## Main theorem

`invariantRationalPairing` introduces the data of the statement and proceeds as follows.

1. **Inputs.** It assembles `P : PolarizedFiniteLevel.Prerequisites` from these published
   theorems: `pullbackTensorComparisonIsIso`, `mumfordBundlePicardZero`,
   `picardZeroUniversalBaseChange`, `picardZeroPullback`, `pullbackTensorComposition`,
   `pullbackTensorUnitCoherence`, `explicitPullbackTensorAssociativity`,
   `tensorMonoidalLeftUnitorComparison`, `pullbackTensorSymmetry`, `dualAbelianBaseChange`
   and `polarizationBaseChange`. The dual abelian scheme is the witness
   `PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A`. `Spec L` is affine, hence
   quasi-separated.
2. **A polarization.** `GroupScheme.fieldAmpleExistence` gives an ample line bundle `M` on
   `A` over `L`. `Picard.fieldBaseChangeAmple` shows that it stays ample after every base
   change to a field. In particular `M` is ample on every fibre over an algebraically closed
   field, which is `PolarizedFiniteLevel.GeometricallyAmpleBundle A M`. Let `lam`
   be its Mumford homomorphism `PolarizedFiniteLevel.lineBundleMumford P A W M` to the dual.
   `PolarizedFiniteLevel.isPolarization_of_nsmul_mumford` with multiplier `1` and
   `algebraicallyClosedFieldPolarizationDivision` shows that `lam` is a polarization.
3. **The characteristic.** `(ℓ : Ω) ≠ 0`, because the unit `hu 1` maps to a unit of `Ω`
   under the ring map of `s`.
4. **The pairing and its nondegeneracy.** Let `e` be
   `primeRationalWeilAlongHomBilinearMap … relativeFiniteWeilTransition (Over.mk s) ℓ lam`.
   It is a `ℚ_ℓ`-bilinear map from the rational Tate module to
   `TateTwist.Rational Γ(Spec Ω, ⊤) ℓ`. Its nondegeneracy (`LinearMap.Nondegenerate`) is
   `primeRationalPolarizationWeilNondegeneracy` (module
   `Langlands.AbelianScheme.Tate.WeilPrimeRationalPolarizationNondegeneracyProof`), applied
   to the polarization `lam` and the geometric point `s`.
5. **Trivializing the twist.** `TateTwist.integralRankOne` (module
   `Langlands.AbelianScheme.Tate.TwistRankProof`) gives a `ℤ_ℓ`-linear isomorphism
   `ℤ_ℓ ≃ TateTwist.Integral Ω ℓ`. The steps below turn it into a `ℚ_ℓ`-linear isomorphism
   `φ : TateTwist.Rational Γ(Spec Ω, ⊤) ℓ ≃ ℚ_ℓ`:
   - compose with `TateTwist.mapEquiv` along `Γ(Spec Ω, ⊤) ≃+* Ω`;
   - extend scalars with `LinearEquiv.baseChange`;
   - apply `TensorProduct.AlgebraTensorModule.rid`.

   The form is `β := e.compr₂ φ`. Both separation conditions of `β` follow from those of
   `e`, because `φ` is injective.
6. **Invariance.** For every `m`, the hypothesis on `L` gives a primitive `ℓ ^ m`-th root of
   unity in `L`. So `levelMonodromy_eq_self_of_isPrimitiveRoot` gives the hypothesis `htw`
   at every level. The finiteness and étaleness of `mu (Spec L) (ℓ ^ m)` come from
   `TateTwist.Geometry.InvertibleOrders.finite` and `.etale`, using `hu m`.
   `primeRationalWeilAlongHomBilinearMap_rationalMonodromyMap` with `torsionFiniteEtale`
   then shows that `e` is invariant, and hence so is `β = φ ∘ e`. The representation
   `rationalMonodromyRepresentation` acts by `rationalMonodromyMap`, and the goal is checked
   in that form.

## Provenance and scope

This proof is a derived assembly of Library results, together with the helper lemmas above.
The mathematical route is the one in the Markdown of the statement. Grothendieck, SGA 7 I,
Exposé IX, 2.5 (registered transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`) gives the Weil pairing along a
polarization, (2.5.1), and its compatibility with the action of `π`. Mumford, *Abelian
Varieties* (1970), §20, printed p. 186 (registered scan `mumford-abelian-varieties-full-scan`)
gives the Riemann form `E^L(x, y) = e_ℓ(x, T_ℓ(φ_L)(y))`. In Lean, the Mumford homomorphism
`lineBundleMumford` of an ample bundle plays the role of `φ_L`. The monodromy acts trivially on the
values because the base field contains the `ℓ`-power roots of unity. The helper lemmas
formalize the argument given in the Markdown of the statement: a primitive root from the
base generates the roots of unity of `Ω` and is fixed by monodromy.

The form `β` depends on the chosen ample bundle and on the chosen generator of the twist. The
theorem asserts only what the statement asks: existence, nondegeneracy and invariance.
Alternation and the comparison with the cyclotomic character for a base field without these
roots of unity are outside its scope.
