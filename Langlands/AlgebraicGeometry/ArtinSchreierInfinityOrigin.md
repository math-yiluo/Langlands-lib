# The Artin–Schreier kernel near infinity: translation and local acyclicity

The module `Langlands.AlgebraicGeometry.ArtinSchreierInfinityOrigin` completes the local
acyclicity of the sheaf `F = j_! ℒ_ψ(x / z)` on `𝔸¹_{Y₀}` of
`Langlands.AlgebraicGeometry.ArtinSchreierInfinityKernel`. The remaining geometric points are
those where `x = 0` and `z = 0`. All declarations are in the namespace
`Langlands.AlgebraicGeometry`.

## Main results

| Declaration | Statement |
| --- | --- |
| `upperStarLowerShriekIsoOfFactor` | `g'^*(j_! A) ≅ g^* A` when `g' = g ≫ j` |
| `nonempty_iso_upperStar_artinSchreierSheaf_of_isAlgClosed` | `y^* ℒ_ψ ≅ T` for every point `y` of `𝔸¹_k` with values in an algebraically closed field |
| `infinityKernelTranslation c a` | the translation `τ_a : x ↦ x + a` of `𝔸¹_{Y₀}`, an isomorphism over `Y₀` |
| `nonempty_iso_upperStar_infinityKernelSheaf_translation` | `h^* F ≅ (h ≫ τ_a)^* F` for every `h : V' ⟶ 𝔸¹_{Y₀}` whose composite to `Y₀` factors through the spectrum of an algebraically closed field |
| `isZero_sheafFiber_forgetSheaf_infinityKernelSheaf` | the stalk of `F` is zero at the geometric points where `z = 0` |
| `isLocallyAcyclicRelative_infinityKernelSheaf` | `𝔸¹_{Y₀} ⟶ Y₀` is locally acyclic relative to `F` at every geometric point |

The last theorem assumes that `T` is finite, `#k` is invertible in `T`, and `ψ(a) - 1` is a unit
for some `a`. It takes as hypotheses the five propositions of
`Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport`: retracts, source open immersions,
finite direct images, universal homeomorphisms, and comparison on the varieties of vanishing
cycles.

## Proofs, as implemented

**Triviality at algebraically closed points.** A point `y` of `𝔸¹_k` with values in an
algebraically closed field is `t ≫ AS_q` for some `t`
(`AffineSpace.exists_comp_artinSchreierMap_eq`). So `y^* ℒ_ψ ≅ t^*(AS_q^* ℒ_ψ) ≅ t^* T ≅ T`, by
`artinSchreierSheafUpperStarIso` and the monoidal unit isomorphism.

**Translation invariance.** Let `h ≫ (𝔸¹_{Y₀} ⟶ Y₀) = σ ≫ s` with `s : Spec Ω ⟶ Y₀`.

- If `s^* z = 0`, then `h^* z = 0`, so the ranges of `h` and of `h ≫ τ_a` avoid `V`. Both
  pullbacks of `F` are zero, by the weil-conjectures lemma
  `Etale.isZero_upperStar_openImmersionLowerShriek_of_disjoint_range`.
- Otherwise `s^* z` is a unit, and `h` and `h ≫ τ_a` factor through `V`. Give `V'` the structure
  morphism `h ≫ (𝔸¹_{Y₀} ⟶ Y₀) ≫ c` to `Spec k`. The two pullbacks of `F` are then the
  Artin–Schreier sheaves `ℒ_ψ(f)` and `ℒ_ψ(f + g)`, with `f = x / z` and `g = a / z`
  (`upperStarLowerShriekIsoOfFactor`, the composition isomorphisms, and equalities of points
  proved on coordinates). The function `g` is pulled back along `σ` from `a / s^* z` on
  `Spec Ω`, so `ℒ_ψ(g) ≅ σ^* T ≅ T`. Then
  `ℒ_ψ(f + g) ≅ ℒ_ψ(f) ⊗ ℒ_ψ(g) ≅ ℒ_ψ(f) ⊗ T ≅ ℒ_ψ(f)`, by the weil-conjectures theorem
  `nonempty_iso_artinSchreierSheafOf_add` and the right unitor.

**Local acyclicity at every point.** Let `x̄` be a geometric point of `𝔸¹_{Y₀}`.

- If `x ≠ 0` at `x̄`, it lies in `W₁`:
  `isLocallyAcyclicAtRelative_infinityKernelSheaf_of_source`.
- If `z ≠ 0` at `x̄`, it lies in `V`:
  `isLocallyAcyclicAtRelative_infinityKernelSheaf_of_open`.
- If `x = z = 0` at `x̄`, let `τ = τ_1`. The point `x̄ ≫ τ` has `x = 1`, so `F` is locally
  acyclic there. The source open immersion hypothesis for the isomorphism `τ`, with
  `τ ≫ (𝔸¹_{Y₀} ⟶ Y₀) = (𝔸¹_{Y₀} ⟶ Y₀)`, gives local acyclicity at `x̄` relative to `τ^* F`. The
  comparison hypothesis then gives it for `F`. Both stalks at `x̄` are zero (`z = 0` there and at
  `x̄ ≫ τ`). On each variety of vanishing cycles `V_t`, the map to `𝔸¹_{Y₀}` composed with the
  projection factors through the geometric point `t` of the strict henselization of `Y₀`. This
  uses the defining property of `localAcyclicityStrictMap` and the pullback square. So
  translation invariance gives the isomorphism of the restrictions of `F` and `τ^* F`, through
  the comparison isomorphisms for the underlying abelian sheaves.

## Source

N. Katz and G. Laumon, *Transformation de Fourier et majoration de sommes exponentielles*, Publ.
Math. IHÉS 62 (1985), proof of Théorème (2.4.1). The point `x = 0` above the point at infinity
is handled by a translation `x ↦ x + a`. Over `z ≠ 0` the change is a twist by the
Artin–Schreier sheaf of `a/z` pulled back from the base. On a test fibre over a geometric
point with `z ≠ 0`, this factor becomes constant. On a test fibre over `z = 0`, both
zero-extended sheaves restrict to zero.
