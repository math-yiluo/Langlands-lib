# Kottwitz's Euler–Poincaré integrality for the automorphic forms of the Harris group

The module `Langlands.Shimura.PEL.HarrisCMAutomorphicKottwitzEulerCharacteristicStatement`
defines one proposition, `CMHarrisAutomorphicKottwitzEulerCharacteristicStatement`, in the
namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. It states it and does not prove it.

## Variables

- Number fields `E` (totally real) and `F` (totally complex), with `F/E` quadratic, and a ring
  `A` that is an algebra over `ℚ`, `E` and `F`, with the scalar towers `E → F → A` and
  `ℚ → E → A`.
- A central simple unitary datum `D : CentralSimpleUnitaryData E F A n` of rank `n`, with
  similitude group `GG` (`D.rationalInvolution`) and finite adelic points
  `GG(𝔸_f) = D.rationalInvolution.FiniteAdelicPoints`.
- A choice of complex embeddings `Φ : (E →+* ℝ) → (F →+* ℂ)` above the real places of `E`, and
  Harris signature charts `C : HarrisSignatureCharts D.toSecondKindInvolution n Φ`: signature
  `(n - 1, 1)` at the distinguished real place `C.distinguished` and definite at the others.
- A number field `K`, a `K`-vector space `W`, finite-dimensional (`[Module.Finite K W]`, a binder
  of the definition), and an algebraic representation
  `ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W` of `GG` over `K`.

These are the data of `CMHarrisKottwitzEulerCharacteristicStatement` in
`Langlands.Shimura.PEL.HarrisTaylorCMKottwitzEulerCharacteristic`, except that the rank `n` and
the embeddings `Φ` are arbitrary here and no Shimura variety or level tower enters.

## The statement

`CMHarrisAutomorphicKottwitzEulerCharacteristicStatement D C ρ` says: assume

- `D.IsDivision`: every nonzero element of `A` is a unit;
- `3 ≤ n`, or there is a real place `τ` other than `C.distinguished`;
- `ρ` is irreducible over an algebraic closure `K̄` of `K`, in the form used by the target
  statement: the action of `GG(K̄)` on `K̄ ⊗_K W` (`ρ.act (AlgebraicClosure K)`) is an irreducible
  representation;

and let `K → ℂ` be an embedding (an `Algebra K ℂ` structure), `π_f` a representation of
`GG(𝔸_f)` on a `K`-vector space `V` that is admissible (`Langlands.IsAdmissible`: smooth, with
finitely generated fixed vectors under every open subgroup) and irreducible after extension of
scalars to `K̄`, and `J` a compact open subgroup of `GG(𝔸_f)`. Then there is an integer `a` with

`∑_{i = 0}^{2(n - 1)} (-1)^i dim_ℂ Hom_{H(J)}((ℂ ⊗_K π_f)^J, M^i_J) = n · a`

in `ℤ`, where

- `(ℂ ⊗_K π_f)^J` is `fixedVectors (baseChangeRepresentation ℂ πf) J.subgroup`, the vectors
  fixed by `J` in the extension of scalars of `π_f` to `ℂ`;
- `H(J)` is the Hecke algebra `LevelHeckeAlgebra ℂ J.subgroup` of `J`-bi-invariant compactly
  supported functions, acting on `J`-fixed vectors, and `Hom_{H(J)}` is the space of
  `H(J)`-linear maps (`→ₗ[LevelHeckeAlgebra ℂ J.subgroup]`);
- `M^i_J` is `quotientDirectSumFixedVectors σ_i J.subgroup`
  (`Langlands.Representation.Smooth.QuotientDirectSumFixedVectors`), the vectors fixed by `J`
  in the direct sum `⊕_χ H^i(𝔤_ℂ, K_∞; 𝒜_χ ⊗ W_{χ⁻¹})` over the homomorphisms
  `χ : positiveRealScalars →* ℂˣ`, where
  `σ_i χ = D.automorphicCharacterCohomologyAction C (D.positiveRealScalarStabilizer C) χ _ _ ρ i`
  of `Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacterCohomology`: `𝒜_χ` is the space
  of automorphic forms of `GG` on which the positive real scalars `ℝ_{>0} ⊆ K_∞` act through
  `χ`, `W_{χ⁻¹}` is the subspace of `ℂ ⊗_K W` on which they act through `χ⁻¹`, and `GG(𝔸_f)`
  acts by right translation of the forms.

The dimension is `Module.finrank`, and the degrees are `i : Fin (2 * (n - 1) + 1)`.

## Origin

R. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §§3–4, printed pp. 657–661, and A. Borel and N. Wallach, *Continuous
Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, 2nd ed. (2000),
§VII.5, printed pp. 147–148. Write `ξ = ℂ ⊗_K W` for the coefficient representation, `m(π)` for
the multiplicity of an irreducible representation `π = π_∞ ⊗ π'_f` of `GG(𝔸)` in the automorphic
forms, and `ep(π_∞ ⊗ ξ) = ∑_i (-1)^i dim H^i(𝔤, K_∞; π_∞ ⊗ ξ)`.

- Since `A` is a division algebra, `GG(ℚ) ℝ_{>0} \ GG(𝔸)` is compact, and the automorphic forms
  decompose discretely with finite multiplicities (Borel–Wallach VII.5.1–5.2). This gives
  `⊕_χ H^i(𝔤_ℂ, K_∞; 𝒜_χ ⊗ W_{χ⁻¹}) ≅ ⊕_π m(π) H^i(𝔤, K_∞; π_∞ ⊗ ξ) ⊗ π'_f` as representations
  of `GG(𝔸_f)`.
- Since `π_f` is irreducible over `K̄`, `ℂ ⊗_K π_f` is irreducible and admissible. If
  `(ℂ ⊗_K π_f)^J = 0` the alternating sum is `0 = n · 0`. Otherwise `(ℂ ⊗_K π_f)^J` is a simple
  `H(J)`-module, and an irreducible admissible `π'_f` has
  `Hom_{H(J)}((ℂ ⊗_K π_f)^J, π'^J_f)` of dimension `1` if `π'_f ≅ ℂ ⊗_K π_f` and `0` otherwise.
  So the alternating sum is `∑_{π_∞} m(π_f ⊗ π_∞) ep(π_∞ ⊗ ξ)`, the left side of Kottwitz's
  identity for the multiplicity of `π_f` in the cohomology (printed p. 655).
- Kottwitz, printed p. 657: `a(π_f) = ∑_{π_∞} m(π_f ⊗ π_∞) tr π_∞(f_∞)` is an integer, for `f_∞`
  a signed pseudo-coefficient of a member of the discrete-series packet `Π_∞⁰` determined by
  `ξ`. Lemma 3.2 (printed p. 659) and Lemma 4.2 (printed p. 660, proved on p. 661) give
  `∑_{π_∞} m(π_f ⊗ π_∞) ep(π_∞ ⊗ ξ) = N_∞ · a(π_f)` with
  `N_∞ = |Π_∞⁰| · |π_0(G(ℝ)/Z(ℝ))|`.
- For the Harris signatures, `|Π_∞⁰| = n` (the index `n!/(n - 1)! = n` of the real Weyl group in
  the complex Weyl group at the distinguished place, `1` at the definite places). When `3 ≤ n`
  or there is a second real place, the signature at some real place is not balanced, so the
  similitude factor of every element of `G(ℝ)` is positive, `G(ℝ)/Z(ℝ)` is connected, and
  `N_∞ = n`. So `a = a(π_f)` works.

The statement is the automorphic form of `CMHarrisKottwitzEulerCharacteristicStatement`: by
Matsushima's formula for the Harris CM tower (`CMHarrisBettiTowerMatsushimaStatement` of
`Langlands.Shimura.PEL.HarrisCMBettiTowerMatsushimaStatement`) the `J`-fixed vectors of the
complexified Betti tower are a direct sum of finitely many copies of `M^i_J`, compatibly with
the Hecke action, and the comparison of Betti and `λ`-adic cohomology carries the `λ`-adic
multiplicity spaces of that statement to the Hecke multiplicity spaces in the Betti tower.
