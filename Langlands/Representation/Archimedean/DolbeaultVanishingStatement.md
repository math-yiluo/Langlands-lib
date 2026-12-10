# Vanishing of the Dolbeault cohomology off the scalar of a central element

Lean module: `Langlands.Representation.Archimedean.DolbeaultVanishingStatement`. It states one
proposition, `DolbeaultVanishingStatement` (a `Prop`-valued definition, namespace
`Langlands.Archimedean`), and proves nothing. The objects are those of the modules
`HermitianGrading` and `DolbeaultComplex`.

## Setting and conventions

`(𝔤, K)` is a `HarishChandraPair` with `𝔤` finite-dimensional (`[FiniteDimensional ℂ L]`) and
`G` a Hermitian grading of it, with eigenspaces `𝔭⁺` and `𝔭⁻` of `ad H₀` (eigenvalues `1`, `−1`).
`K` acts on `U(𝔤)` by `envelopingAd`, and `IsCentreKPart z u` (module `HermitianGrading`) says
that `u ∈ U(𝔨)` is central in `U(𝔨)`, fixed by `K`, and `z − u ∈ U(𝔤) 𝔭⁻`.

*The complex* (module `DolbeaultComplex`). `V` is a `𝔤`-module (`π`) with an action `ρ` of `K`;
`E` is a `𝔨`-module (`σ`) with an action `σK` of `K`. `C^q(V; E)` (`dolbeaultCochains`) is the
space of alternating maps `(𝔭⁻)^q → Hom(E, V)` equivariant for `𝔨` and `K`, `H^q(C^•(V; E))`
(`dolbeaultCohomology`) is cocycles modulo coboundaries, and the index `I(V; E)`
(`dolbeaultIndex`) is `Σ_{q ≤ dim 𝔭⁻} (−1)^q dim C^q(V; E)`. `u_E` and `z_V` are the images of
`u ∈ U(𝔨)` and `z ∈ U(𝔤)` in `End(E)` and `End(V)` (`UniversalEnvelopingAlgebra.lift`).

*Compatibility.* For `V`: `ρ(k) π(X) v = π(Ad(k) X) ρ(k) v`, the last condition of `IsGKModule`
(module `HarishChandraPair`), and nothing else. For `E`:
`σK(k) σ(X) e = σ(Ad(k) X) σK(k) e`. `E` need not be finite-dimensional.

## The statement

`DolbeaultVanishingStatement`: for `E` as above, `z` central in `U(𝔤)` and fixed by `K`, `u`
with `IsCentreKPart z u`, a scalar `μ` with `u_E = μ · 1`, and `V` as above such that
`z_V − μ` is bijective on `V`:

1. every `H^q(C^•(V; E))` is zero (`Subsingleton`);
2. if every `C^q(V; E)` is finite-dimensional, then `I(V; E) = 0`.

*Why it holds.* By `DolbeaultCentreHomotopyStatement`, `c ↦ z_V ∘ c − c ∘ u_E = (z_V − μ) ∘ c`
is null-homotopic on `C^•(V; E)`. It is bijective on each `C^q(V; E)`, because `z_V − μ` is a
bijective `(𝔤, K)`-map (`z` is central and fixed by `K`), so its inverse preserves the cochains.
A bijective chain endomorphism homotopic to zero forces every cocycle to be a coboundary. A
finite complex of finite-dimensional spaces with no cohomology has Euler characteristic `0`
(cochains of degree `q > dim 𝔭⁻` vanish).

## Changes from the informal formulation

* Hypotheses on `V` and `E` are weaker than "`(𝔤, K)`-module" and "finite-dimensional
  `(𝔨, K)`-module": only the compatibility conditions above are assumed.
* The vanishing of the cohomology is stated as well; the vanishing of the index follows from it.
* "When the index is defined" is the hypothesis that every `C^q(V; E)` is finite-dimensional;
  `dolbeaultIndex` is the alternating sum of the dimensions, which is the index under this
  hypothesis.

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
  The statement here is the analogous vanishing for the Dolbeault complex on the single
  eigenspace `𝔭⁻` with a coefficient `E`. It is derived, not taken from Labesse; identifying the
  Dirac index with a Dolbeault index would have to account for the spinorial coefficient and
  the choice of polarization.
* A. Knapp and D. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  1995 (file `Knapp-Vogan--Cohomological induction and unitary representations (book)--1995.pdf`,
  SHA256 `c41bc01a21f09a611f033a502dcdc3eceb34f4c854c274dbf3bfc7a8bc84d824`): Theorem 4.149
  (Casselman–Osborne, printed p. 312), of which the null-homotopy used above is a cochain-level
  form.
