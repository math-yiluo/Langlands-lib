# The character of a square-integrable representation near the identity

Module `Langlands.JacquetLanglands.SquareIntegrableCharacterNearIdentityStatement`. It defines
the `Prop`-valued
`Langlands.JacquetLanglands.SquareIntegrableCharacterNearIdentityStatement.{u, uV}`. The module
states the result and does not prove it.

Source: Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle*, Mém. SMF 124 (2011), cited as HL, II.6.7 (printed p. 123).

## The statement in words

Let `F : Type u` be a nonarchimedean local field (`[Field F] [ValuativeRel F]
[TopologicalSpace F] [IsNonarchimedeanLocalField F]`) with `[CharZero F]`, let `0 < n`, and
give `G = GL_n(F) = GeneralLinear n F` the instances `LocalFieldTopology.generalLinear_t2Space`,
`generalLinear_locallyCompactSpace` and `generalLinear_totallyDisconnectedSpace`. Let
`V : Type uV` be a complex vector space and `π : Representation ℂ G V` with
`hπ : IsAdmissible π`, `π.IsIrreducible` and `IsSquareIntegrable π` (square-integrable modulo
the centre, with unitary central character). Then there are `c : ℂ` with `c ≠ 0` and
`U ∈ nhds (1 : G)` such that `HasCharacterValue π hπ γ c` for every `γ ∈ U` with
`IsRegularElliptic γ`.

`HasCharacterValue π hπ γ c` says that, for every Haar measure on `G` (with the Borel
σ-algebra), the distribution character of `π` equals `c` times that measure on the test
functions supported in some open neighbourhood of `γ`. So the statement says that
Harish-Chandra's character function `Θ_π` takes the same nonzero value `c` at all regular
elliptic elements near `1`.

## Origin

In II.6.7 (printed p. 123), for a discrete series `τ₀` of `GL_n` over a local field, HL write
that its character function `Θ_{τ₀}` is equal to a nonzero constant in a neighbourhood of `1`
in the set of regular elliptic elements, which is known for example from the Jacquet–Langlands
correspondence. The derivation from that correspondence runs as follows. Let `D` be a central
division algebra of dimension `n²` over `F`.

- The Jacquet–Langlands correspondence attaches to `π` an irreducible smooth representation
  `π'` of `Dˣ` with `Θ_π(γ) = (-1)^(n-1) Θ_{π'}(γ')` whenever the regular elliptic `γ ∈ G`
  and the regular `γ' ∈ Dˣ` have the same characteristic polynomial. Every regular elliptic
  `γ` has such a `γ'`.
- `π'` is finite-dimensional, since `Dˣ / F^×` is compact. It is trivial on a subgroup
  `1 + P_D^m`, which is open, compact and normal, so `Θ_{π'}(γ') = dim π'` for `γ'` in it.
- If `γ'` and `γ` have the same characteristic polynomial `P`, then
  `Nrd(1 - γ') = P(1) = det(1 - γ)`. As `γ → 1`, `det(1 - γ) → 0`, so `v_D(1 - γ')` grows
  and `γ' ∈ 1 + P_D^m` for `γ` close enough to `1`.

Hence `Θ_π(γ) = (-1)^(n-1) dim π'`, a nonzero constant, at the regular elliptic `γ` near `1`.
This file does not contain the existence of `D` or the correspondence.

## Conventions

The definitions are used under their published names: `IsSquareIntegrable` (module
`Langlands.JacquetLanglands.EssentiallySquareIntegrable`), `HasCharacterValue` (module
`Langlands.JacquetLanglands.LocalCharacter`) and `IsRegularElliptic` (module
`Langlands.JacquetLanglands.RegularElliptic`). `CharZero F` and `0 < n` are the hypotheses of
`Langlands.BaseChange.DeterminantSlicePseudoCoefficientExistenceStatement`. For `n = 0` there is no regular elliptic element, since the characteristic
polynomial `1` is not irreducible.

## Sources

- Guy Henniart and Bertrand Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. Soc. Math. Fr. 124 (2011). Retained source
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
  `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0` (PDF page = printed
  page + 8). II.6.7 (printed p. 123): "la fonction caractère `Θ_{τ₀}` est égale à une
  constante non nulle au voisinage de 1 dans `G(F_{v₀})_e`", by the Jacquet–Langlands
  correspondence.
