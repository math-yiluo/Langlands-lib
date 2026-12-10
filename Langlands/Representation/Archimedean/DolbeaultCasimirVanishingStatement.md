# Vanishing of the Dolbeault cohomology off the Casimir scalar

Lean module: `Langlands.Representation.Archimedean.DolbeaultCasimirVanishingStatement`. It states
one proposition, `DolbeaultCasimirVanishingStatement` (a `Prop`-valued definition, namespace
`Langlands.Archimedean`), and proves nothing. The objects are those of the modules
`HermitianGrading`, `DolbeaultComplex` and `WignerLemma`.

## Setting and conventions

`(𝔤, K)` is a `HarishChandraPair` with `𝔤` finite-dimensional (`[FiniteDimensional ℂ L]`) and
`G` a Hermitian grading of it, with eigenspaces `𝔭⁺` and `𝔭⁻` of `ad H₀` (eigenvalues `1`, `−1`)
and projections `pr₊`, `pr₀`, `pr₋` onto `𝔭⁺`, `𝔨`, `𝔭⁻`.

*Casimir data.* A finite family of pairs `(aᵢ, bᵢ)` of elements of `𝔤`, as in `WignerLemma`,
with the hypotheses

* `hsym`: `Σᵢ aᵢ ⊗ bᵢ = Σᵢ bᵢ ⊗ aᵢ`;
* `hinv`: `Σᵢ ([x, aᵢ] ⊗ bᵢ + aᵢ ⊗ [x, bᵢ]) = 0` for every `x ∈ 𝔤`;
* `hK`: `Σᵢ Ad(k) aᵢ ⊗ Ad(k) bᵢ = Σᵢ aᵢ ⊗ bᵢ` for every `k ∈ K`.

`Ω_V = Σᵢ π(aᵢ) π(bᵢ)` is `casimirOperator`, with no factor; `Ω_𝔨 = Σᵢ pr₀(aᵢ) pr₀(bᵢ) ∈ U(𝔨)`,
`Z = Σᵢ [pr₊(aᵢ), pr₋(bᵢ)] ∈ 𝔨`, and `Ω_𝔨 − Z ∈ U(𝔨)` is `casimirKPart` (module
`HermitianGrading`).

*The complex* (module `DolbeaultComplex`). `V` is a `𝔤`-module (`π`) with an action `ρ` of `K`
satisfying `ρ(k) π(X) v = π(Ad(k) X) ρ(k) v` (the last condition of `IsGKModule`) and nothing
else; `E` is a `𝔨`-module (`σ`) with an action `σK` of `K`, with no compatibility assumed between
`σK` and `σ`. `C^q(V; E)` (`dolbeaultCochains`) is the space of alternating maps
`(𝔭⁻)^q → Hom(E, V)` equivariant for `𝔨` and `K`, `H^q(C^•(V; E))` (`dolbeaultCohomology`) is
cocycles modulo coboundaries, and `I(V; E)` (`dolbeaultIndex`) is
`Σ_{q ≤ dim 𝔭⁻} (−1)^q dim C^q(V; E)`.

## The statement

`DolbeaultCasimirVanishingStatement`: under `hsym`, `hinv`, `hK`, if `(Ω_𝔨 − Z)_E = c_E · 1` and
`Ω_V − c_E` is bijective on `V`:

1. every `H^q(C^•(V; E))` is zero (`Subsingleton`);
2. if every `C^q(V; E)` is finite-dimensional, then `I(V; E) = 0`.

*Why it holds.* By `DolbeaultCasimirHomotopyStatement`, `d̄h + hd̄ = ½ (Ω_V − c_E)` on the
cochains, and `Ω_V − c_E` commutes with `𝔤` and with `K` (invariance of the Casimir data), so it
is a bijective endomorphism of the complex homotopic to zero; hence every cocycle is a
coboundary, and a finite complex of finite-dimensional spaces with no cohomology has Euler
characteristic `0`. Neither `DolbeaultCentreHomotopyStatement` nor any compatibility on `E` is
used.

## Changes from the informal formulation

* Hypotheses on `V` and `E` are weaker than "`(𝔤, K)`-module" and "finite-dimensional
  `(𝔨, K)`-module".
* The vanishing of the cohomology is stated as well; the vanishing of the index follows from it.
* "When the index is defined" is the hypothesis that every `C^q(V; E)` is finite-dimensional.

## Sources

* J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
  607–616 (file `Labesse--Pseudo-coefficients tres cuspidaux et K-theorie--1991.pdf`, SHA256
  `dd9de6d6e201eba79be88239c926c698a815a3a1a4712f3308437b153fc7926a`), as background. In §1,
  printed p. 609, a choice of positive noncompact roots gives `𝔭_ℂ = 𝔭⁺ ⊕ 𝔭⁻`, and the spin
  module `S = Λ 𝔭⁺` is graded as `S⁺ ⊕ S⁻` by the even and odd exterior powers of `𝔭⁺`.
  Proposition 1 there, at the end of §1, identifies a signed tensor square of `[S⁺] − [S⁻]` with
  the alternating sum `Σ_i (−1)^i [Λ^i 𝔭_ℂ]` of the exterior powers of all of `𝔭_ℂ`. In §2,
  printed p. 609, the Dirac index of an admissible `(𝔤, K)`-module `π` with respect to an
  effective spinorial representation `γ` of `K̃` is defined as
  `dim Hom_K(γ ⊗ S⁺, π) − dim Hom_K(γ ⊗ S⁻, π)`. Proposition 2, printed p. 610, proved there by
  a citation of Atiyah and Schmid, states that for irreducible `π` and `γ` this index is nonzero
  only if `j_𝔱^*(λ_γ + ρ_K)` is the infinitesimal character of `π`. Here `λ_γ` is the
  `P_K`-dominant weight of `γ`; `𝔱 = Lie(T)` for the compact Cartan subgroup `T ⊂ K` chosen in
  §1, printed p. 608, with `P_K` the positive compact roots of `T`; and, for a Cartan subalgebra
  `𝔥` of `𝔤`, `j_𝔥 : Z(𝔤_ℂ) → S(𝔥_ℂ)^W` is the Harish-Chandra isomorphism (printed p. 610).
  The statement here is the analogous vanishing, for the Casimir operator alone, for the
  Dolbeault complex on the single eigenspace `𝔭⁻` with a coefficient `E`. It is derived from
  `DolbeaultCasimirHomotopyStatement`, not taken from Labesse.
