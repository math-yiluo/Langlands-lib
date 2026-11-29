# Elliptic orbital nonvanishing from the simple local trace formula

Module `Langlands.BaseChange.DeterminantSliceEllipticNonvanishingReduction`. It defines the
`Prop`-valued
`Langlands.BaseChange.DeterminantSliceEllipticNonvanishingReductionStatement.{u, uV}` and proves
it as `Langlands.BaseChange.determinantSliceEllipticNonvanishing_reduction`.

Source: Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle*, Mém. SMF 124 (2011), cited as HL, II.6.7 (printed p. 123), for
`E = F` and `σ = 1`.

## The statement

`DeterminantSliceEllipticNonvanishingReductionStatement.{u, uV}` is the implication

  `DeterminantSliceEllipticOrbitalCharacterStatement.{u, uV} →`
  `JacquetLanglands.SquareIntegrableCharacterNearIdentityStatement.{u, uV} →`
  `DeterminantSliceEllipticNonvanishingStatement.{u, uV}`.

The three propositions are defined, and not proved, in the modules
`Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacterStatement`,
`Langlands.JacquetLanglands.SquareIntegrableCharacterNearIdentityStatement` and
`Langlands.BaseChange.DeterminantSliceEllipticNonvanishing`. In words, for a nonarchimedean
local field `F` of characteristic zero, `0 < n`, `G = GL_n(F)` and an irreducible admissible
square-integrable `π` with central character `χ` (carrier in universe `uV`):

- the first premise says that for every `f ∈ C^∞_c(G)` with the clauses (a), (b) and (n) of
  `DeterminantSlicePseudoCoefficientExistenceStatement`, the orbital integral of `f` at a
  regular elliptic `γ` with `|det γ| = 1` is `c · conj θ` with `c > 0`, for every
  character value `θ` of `π` at `γ` (the simple local trace formula, HL II.4.10, Lemme 1);
- the second premise says that the character of `π` has one nonzero value `c₀` at all regular
  elliptic elements of a neighbourhood of `1` (HL II.6.7);
- the conclusion says that every such `f` has nonzero orbital integrals at the regular elliptic
  elements of a neighbourhood of `1`, for every right Haar measure on the centralizer and every
  compatible quotient measure. This is clause (d) of the existence statement.

All three propositions use the same universes `u` (the field) and `uV` (the carriers), and
the implication instantiates them there.

## The proof

This is the argument of HL II.6.7 at the place `v₀`, where the nonvanishing of the orbital
integrals of the pseudo-coefficient near `1` is read off from the local trace formula and the
constancy of the character.

`determinantSliceEllipticNonvanishing_reduction` takes the two premises `hK` and `hC` and
introduces the data of the conclusion: `F`, `n`, `0 < n`, the local Borel σ-algebra on `G`,
`V`, `π`, `hπ`, irreducibility, square-integrability, `χ`, the central character, the Haar
measure `μ`, `f` and the hypotheses (a), (b) and (n).

1. `hC` applied to `π` gives `c₀ ≠ 0` and `U ∈ nhds 1` with `HasCharacterValue π hπ γ c₀` for
   every regular elliptic `γ ∈ U`.
2. The neighbourhood for the conclusion is `U ∩ ker |det|`, where `|det|` is
   `JacquetLanglands.determinantNorm F n`. The kernel is open
   (`JacquetLanglands.isOpen_determinantNorm_ker`) and contains `1`, so the intersection is a
   neighbourhood of `1` (`Filter.inter_mem`).
3. Let `γ` be a regular elliptic element of the intersection, `μγ` a right Haar measure on its
   centralizer and `νγ` a compatible quotient measure. Then `|det γ| = 1`, and `hK`, applied
   with `θ = c₀`, gives a real `c > 0` with `orbitalIntegral γ νγ ⇑f = c * star c₀`.
4. The product is nonzero: `(c : ℂ) ≠ 0` because `c > 0` (`Complex.ofReal_ne_zero`), and
   `star c₀ ≠ 0` because `c₀ ≠ 0` (`star_ne_zero`).

## Provenance

HL II.6.7 combines the ellipticity of pseudo-coefficients (II.5.14, Proposition 2), the simple
local trace formula (II.4.10, Lemme 1) and the constancy of the character near `1`, for a
pseudo-coefficient in `C^∞_c(G, ω)`. The first premise packages the first two of these for
compactly supported functions normalized on determinant slices. The Markdown of
`DeterminantSliceEllipticOrbitalCharacterStatement` explains the passage through the central
average and the restriction to `|det γ| = 1`. The second premise is the third ingredient. The
module proves the remaining step: the intersection with the open subgroup `|det| = 1` and the
nonvanishing of the product.

## Sources

- Guy Henniart and Bertrand Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. Soc. Math. Fr. 124 (2011). Retained source
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
  `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0` (PDF page = printed
  page + 8). II.6.7 (printed p. 123): the nonvanishing of the orbital integral of a
  pseudo-coefficient at a regular elliptic element near `1`, from II.4.10, Lemme 1 (printed
  p. 93), II.5.14, Proposition 2 (printed p. 115), and the constancy of the character near `1`.
