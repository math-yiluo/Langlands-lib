# Euler–Poincaré functions from Casimir multipliers: the proof

Module: `Langlands.Representation.RealReductive.EulerPoincareFunctionReductionProof`,
namespace `Langlands.RealReductive`.

This module proves `EulerPoincareFunctionReductionStatement`, given two further facts about
`R`: the existence of a Casimir form whose form is the involution-invariant trace form
(`TraceCasimirFormStatement`), and the containment of small Cartan tubes in neighbourhoods
of `K` (`CartanTubeNeighborhoodStatement`). It does not prove those two statements. The
implication is `EulerPoincareFunctionCasimirFormStatement`, which the theorem
`eulerPoincareFunctionCasimirForm` proves.

**Theorem** (`eulerPoincareFunctionReduction_of_traceCasimirForm R hT hC`). For a real
reductive group `R` with `TraceCasimirFormStatement R` and `CartanTubeNeighborhoodStatement R`,
`EulerPoincareFunctionReductionStatement R` holds. Assume the Casimir multipliers
(`KFiniteMultiplierStatement`), the Euler–Poincaré principle
(`EulerPoincarePrincipleStatement`) and inner type. Let `F` be a finite-dimensional
representation, `μ` a Haar measure on `G` and `W` a neighbourhood of `K`. Then there is a
smooth, compactly supported, bi-`K`-finite `f` with support in `W` whose trace on every
admissible Hilbert representation `π` of finite length is `ep(𝔤, K; π ⊗ F)`.

This is the construction of Euler–Poincaré functions of Clozel–Delorme (*Le théorème de
Paley–Wiener invariant pour les groupes de Lie réductifs*, Invent. Math. 77 (1984)) and
Labesse (*Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
Proposition 12, pp. 615–616). The proof uses Casimir multipliers as in Clozel's proof of
Proposition 3.7 (*Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), pp. 114–115).

## Main declarations

- `sum_lagrange_mul_eq_one E hz β hβ`: **Lagrange interpolation.** For a finite set
  `E ⊆ ℂ`, `z ∈ E` and values `β w` with `β z = 1`,
  `∑_{w ∈ E} (∏_{w' ≠ w} (w − w'))⁻¹ · (∏_{w' ≠ w} (z − w')) · β w = 1`. Only the term
  `w = z` survives.
- `RealReductiveGroup.exists_eulerPoincareFunction_of_casimirForm`: the construction for a
  given Casimir form `B`. Its other inputs are an adapted basis `Y` that is orthonormal for
  the trace form, with Casimir element `Ω = R.casimir Y s` in the centre, and `ε > 0` such
  that the Cartan tubes of `B` of radius `< ε` lie in `W`.
- `eulerPoincareFunctionReduction_of_traceCasimirForm`: the theorem above. It takes the
  Casimir form `B` from `TraceCasimirFormStatement`, an adapted orthonormal basis from
  `RealReductiveGroup.exists_adapted_orthonormal_basis`, the central Casimir element from
  `RealReductiveGroup.casimir_mem_envelopingCenter`, adaptedness of the basis for `B` from
  `RealReductiveGroup.CasimirForm.isAdaptedBasis_of_lieTraceForm`, and `ε` from
  `CartanTubeNeighborhoodStatement`. The smoothness, compact support and bi-`K`-finiteness of
  `f` come from `f ∈ R.biKFiniteTestFunctions`.
- `eulerPoincareFunctionCasimirForm R : EulerPoincareFunctionCasimirFormStatement R`: the same
  theorem in the form of the Library statement of the implication.

## The construction

Let `h = R.eulerPoincareDensity F`. By `RealReductiveGroup.isKFiniteDensity_eulerPoincareDensity`
(module `EulerPoincareDensityKFinite`) it is a `K`-finite density, so
`a = R.densityOperator h` (the measure `h dk`) lies in the algebra of `K`-finite distributions.
Apply `KFiniteMultiplierStatement` with the identity automorphism, `B`, the basis `Y` and `μ`.
It gives the multiplier map `M` with clauses (M1), (M3), (M4).

Let `E` be the set of eigenvalues of the Casimir operator `Ω_F = ∑ π_F(aⱼ) π_F(bⱼ)` on the
Harish-Chandra module of `F` (`eigenvalueFinset`). Here `∑ aⱼ ⊗ bⱼ` is the tensor of `Ω`
(`casimirLeft`, `casimirRight`, module `CasimirTensorData`). For each `w ∈ E`, clause (M4)
gives multipliers whose radii tend to `0` and whose transforms are `1` at every infinitesimal
character `χ` with `χ(Ω) = w`. Pick one, `β_w`, of radius `< ε`. Let `γ_w` be `β_w` shifted by
the other eigenvalues (`CasimirMultiplier.shiftList`, module `CasimirMultiplierShift`), so that
`H_{γ_w}(z) = ∏_{w' ≠ w} (z − w') · H_{β_w}(z)` with the same radius. Put

`f = ∑_{w ∈ E} c_w · M(γ_w)(a)`, `c_w = ∏_{w' ≠ w} (w − w')⁻¹`.

*Support.* By (M3) each `M(γ_w)(a)` is supported in the Cartan tube of radius `< ε`, which
lies in `W`. So the closed support of the finite sum lies in `W`.

*Traces on irreducible modules.* Let `π` be admissible with irreducible Harish-Chandra module.
In inner type it has an infinitesimal character `χ`
(`exists_hasSpecifiedInfinitesimalCharacter_of_isIrreducible`, module
`CasimirMultiplierTrace`). Let `c` be a trace of `π(h dk)` over `K` and `z = χ(Ω)`. Clause (M1)
says `π(M(γ_w)(a)) = H_{γ_w}(z) π(h dk)` on Harish-Chandra vectors. So `π(M(γ_w)(a))` has trace
`H_{γ_w}(z) c` (`hasTraceOn_top_of_densityOperator`), and by linearity
(`HasTraceOn.const_smul`, `HasTraceOn.sum`) `π(f)` has trace
`∑_w c_w H_{γ_w}(z) c`. There are two cases.

- If `z ∈ E`, the sum is `c` by `sum_lagrange_mul_eq_one`, since `H_{β_z}(z) = 1`.
- If `z ∉ E`, then `c = 0`. An irreducible module has finite length
  (`GKModule.hasFiniteLength_of_isIrreducible`), so the Euler–Poincaré principle gives
  `c = ep(𝔤, K; π ⊗ F)`, and this vanishes by Wigner's lemma
  (`RealReductiveGroup.eulerPoincare_eq_zero_of_casimirOperator`, module
  `EulerPoincareCasimirVanishing`). Its hypotheses hold: the tensor of `Ω` is symmetric and
  invariant under `𝔤_ℂ` and `Ad(K)` (module `CasimirTensorData`), and its operator on `π` is
  `χ(Ω)` (`casimirOperator_casimirLeft`).

In both cases `π(f)` has trace `c`.

*Finite length.* `hasTraceOn_top_of_hasFiniteLength` (module `FiniteLengthTraceExtension`)
carries "every trace of `h dk` over `K` is a trace of `f` over `G`" from irreducible modules to
modules of finite length. The Euler–Poincaré principle gives the trace `ep(𝔤, K; π ⊗ F)` of
`h dk` there, which is therefore the trace of `π(f)`.
