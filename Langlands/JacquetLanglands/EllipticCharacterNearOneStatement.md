# The elliptic character of a discrete series representation near the identity

Lean module: `Langlands.JacquetLanglands.EllipticCharacterNearOneStatement`.

## Statement

`EllipticCharacterNearOneStatement.{u, uV}` is the following proposition. Let `F : Type u` be a
nonarchimedean local field of characteristic zero (`IsNonarchimedeanLocalField F`,
`CharZero F`) and `n` a natural number, and give `GL_n(F)` its topology from `F`
(`LocalFieldTopology.generalLinear_t2Space`, `generalLinear_locallyCompactSpace`,
`generalLinear_totallyDisconnectedSpace`). Let `π` be a representation of `GL_n(F)` on a complex
vector space `V : Type uV`, with an admissibility proof `hπ`, that is irreducible
(`π.IsIrreducible`) and essentially square-integrable (`IsEssentiallySquareIntegrable π`: some
twist `|det|^{-s} ⊗ π` with `s` real is square-integrable modulo the center). Then there are a
complex number `c ≠ 0` and a neighbourhood `U` of `1` in `GL_n(F)` such that
`HasCharacterValue π hπ γ c` for every `γ ∈ U` with `IsRegularElliptic γ`.

`IsRegularElliptic γ` says that the characteristic polynomial of `γ` is separable and
irreducible over `F` (`Langlands.JacquetLanglands.RegularElliptic`).
`HasCharacterValue π hπ γ c` (`Langlands.JacquetLanglands.LocalCharacter`) says that, for every
Haar measure `μ` on `GL_n(F)`, the distribution character `f ↦ tr π(f)` equals `c ∫ f dμ` on
the test functions supported in some open neighbourhood of `γ`. So the proposition says that
Harish-Chandra's character function of `π` takes one nonzero value `c` on the regular elliptic
elements near `1`. The constant `c` does not depend on `γ`; the neighbourhood of `γ` on which
the distribution is `c` times Haar measure may.

The proposition is stated and not proved in this module.

## Source

Henniart and Lemaire, *Changement de base et induction automorphe pour `GL_n` en
caractéristique non nulle*, Mémoires de la Société Mathématique de France, nouvelle série,
no. 124 (2011), DOI 10.24033/msmf.436, II.6.7, printed p. 123 (PDF p. 131), literature ID
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`. In the global
argument of §II.6 the local field has positive characteristic (§II.6.1, printed p. 118, PDF
p. 126), and `τ₀` is a discrete series of `G(F_{v₀}) = GL_n(F_{v₀})` at a place `v₀` of a function
field. For it they write that one knows, for instance from the Jacquet–Langlands correspondence,
that the character function `Θ_τ₀` equals a nonzero constant near `1` in the elliptic set
`G(F_{v₀})_e`. The proposition of this module is the same assertion over a local field of
characteristic zero; the next paragraph gives the argument in that case, from the
characteristic-zero Jacquet–Langlands correspondence of Deligne, Kazhdan and Vignéras. The
proposition is formulated for irreducible essentially square-integrable representations, which
include the discrete series. Near `1` the twist by `|det|^s` does not change the character, since
`|det| = 1` there.

The route through the Jacquet–Langlands correspondence, in characteristic zero
(Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples p-adiques*, in
Bernstein–Deligne–Kazhdan–Vignéras 1984, introduction, printed pp. 33–34, literature ID
`bdkv-1984-representations-local-field`; the principal theorem on printed p. 34 relates the
characters on corresponding regular elliptic elements), is as follows. Let `D` be a central division algebra of
dimension `n²` over `F` and `π'` the irreducible smooth representation of `Dˣ` attached to `π`, so
that `Θ_π(γ) = (-1)^(n-1) tr π'(γ')` whenever the regular elliptic `γ` and `γ' ∈ Dˣ` have the same
characteristic polynomial. The representation `π'` is finite-dimensional and trivial on
`1 + 𝔭_D^k` for some `k`. If `γ` is close to `1`, then `det(γ - 1)` is small, and so is the reduced
norm of `γ' - 1`, which is the same number up to sign; hence `γ' ∈ 1 + 𝔭_D^k` and
`Θ_π(γ) = (-1)^(n-1) dim π'`.

In rank `0` no element is regular elliptic, because the characteristic polynomial `1` is a unit.
In rank `1` every element is regular elliptic. An irreducible admissible representation of the
abelian group `GL_1(F)` is one-dimensional and trivial on an open subgroup, and the proposition
holds with `c = 1` on that subgroup.

## Relation to other statements

The Library's statement `Langlands.JacquetLanglands.JacquetLanglandsCharZeroStatement`
(`Langlands.JacquetLanglands.Statements`) formulates the Jacquet–Langlands correspondence with
the relation `IsJacquetLanglandsPair`; `IrreducibleDivisionUnitsFiniteDimensional`
(`Langlands.JacquetLanglands.CharacterStatements`) states the finite-dimensionality of the
irreducible smooth representations of `Dˣ`. The proposition of this module is the consequence of
these used by Henniart and Lemaire in II.6.7. Combined with Harish-Chandra's integral formula for
the elliptic orbital integrals of a matrix coefficient
(`Langlands.BaseChange.EllipticOrbitalCoefficientStatement`), it shows that a matrix coefficient of
a supercuspidal representation has nonzero elliptic orbital integrals near `1`.
