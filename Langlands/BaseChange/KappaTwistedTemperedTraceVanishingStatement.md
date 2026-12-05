# `κ`-twisted traces vanishing on the tempered spectrum vanish on every irreducible representation

The module `Langlands.BaseChange.KappaTwistedTemperedTraceVanishingStatement` states, as the
proposition `KappaTwistedTemperedTraceVanishingStatement.{u, uW, uV}`, that the `κ`-twisted
traces of a Schwartz–Bruhat function on `GL_n(F)` vanish on every irreducible admissible
representation as soon as they vanish on the irreducible admissible tempered ones. The module
states this and does not prove it.

## Notation (Library)

- `IsKappaIntertwiner κ π A` (module `Langlands.BaseChange.KappaLift`): `A ≠ 0` and
  `π(g) ∘ A = κ(det g) · (A ∘ π(g))` for every `g ∈ GL_n(F)`; that is, `A` is a nonzero
  intertwiner from `(κ ∘ det) ⊗ π` to `π`.
- `twistedDistribution μ π hπ A φ` (module `Langlands.BaseChange.TwistedCharacter.Basic`): the
  trace of the finite-rank operator `π(φ) ∘ A`, where `π(φ) = ∫ φ(g) π(g) dμ(g)`.
- `IsTemperedRep π` (module `Langlands.BaseChange.PseudoCoefficient`): `π` is tempered.
  `IsAdmissible π`: `π` is smooth with finite-dimensional spaces of fixed vectors under open
  subgroups. `Representation.IsIrreducible` is Mathlib's irreducibility predicate.
- `SchwartzBruhat (GeneralLinear n F)` (namespace `Langlands.HarmonicAnalysis`): locally
  constant compactly supported functions `GL_n(F) → ℂ`.

## Statement

The universes are `u` for the field `F`, `uW` for the spaces of the tempered representations of
the hypothesis and `uV` for the spaces of the representations of the conclusion.

Let `F : Type u` be a nonarchimedean local field of characteristic zero
(`[ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]`), `n` and
`d` positive integers, and `κ : Fˣ →* Circle` a continuous character with `κ ^ d = 1`. The
statement introduces the instances `T2Space`, `LocallyCompactSpace` and
`TotallyDisconnectedSpace` on `GL_n(F)` (lemmas `LocalFieldTopology.generalLinear_*`) and the
Borel σ-algebra on `GL_n(F)`. Let `μ` be a Haar measure on `GL_n(F)` and `φ` a Schwartz–Bruhat
function on `GL_n(F)`.

Assume `twistedDistribution μ π hπ A φ = 0` for every complex vector space `W : Type uW`, every
`π : Representation ℂ (GeneralLinear n F) W` with `hπ : IsAdmissible π`, `π.IsIrreducible` and
`IsTemperedRep π`, and every `A` with `IsKappaIntertwiner κ π A`.

Then `twistedDistribution μ π hπ A φ = 0` for every complex vector space `V : Type uV`, every
`π : Representation ℂ (GeneralLinear n F) V` with `hπ : IsAdmissible π` and `π.IsIrreducible`,
and every `A` with `IsKappaIntertwiner κ π A`.

For `κ = 1` and `A` the identity this is the passage from tempered to all irreducible
characters in Variante 1 of Deligne–Kazhdan–Vignéras A.2.a.

## Sources and correspondence

- Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples `p`-adiques*, in
  Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur un corps local*
  (1984), `bdkv-1984-representations-local-field`, SHA-256
  `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3`, A.2.a, Variantes 1),
  printed p. 45: if `tr π(φ) = 0` for every irreducible tempered `π`, then, "par un argument de
  densité et la classification de Langlands", `tr π(φ) = 0` for every irreducible `π`. That is
  the untwisted case.
- Henniart–Lemaire, *Changement de base et induction automorphe pour GLₙ en caractéristique non
  nulle* (2011), source ID
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
  `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`, II.5.14, Proposition 1 (1),
  printed pp. 114–115, gives the same argument for traces twisted by a field automorphism of
  finite order; the Library proves that version as
  `Langlands.BaseChange.twistedDistribution_eq_zero_of_tempered` (module
  `Langlands.BaseChange.TwistedTemperedTraceVanishing`). The present statement is the version
  for the twist by `κ ∘ det`. Waldspurger, *Sur les intégrales orbitales tordues pour les
  groupes linéaires : un lemme fondamental*, Canad. J. Math. 43 (1991),
  `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`, Lemme III.1, printed
  pp. 858–859, needs it when the global argument of Deligne–Kazhdan–Vignéras is adapted to
  `κ`-orbital integrals: the local components of the automorphic representations on the
  spectral side of the trace formula are not known to be tempered.

The statement is derived: no source prints it in this form. Its hypotheses are those of the
Library's `KappaTwistedTemperedOrbitalDensityStatement` (module
`Langlands.BaseChange.KappaTwistedTemperedOrbitalDensityStatement`), with the condition on `κ`
weakened to finite order, and the conclusion allows a second universe for the representation
spaces.

## Why it is true (sketch)

The following outline is explanation only; the module proves nothing.

1. Let `π` be irreducible with a `κ`-intertwiner `A`, so `π ≅ (κ ∘ det) ⊗ π`. By the Langlands
   classification `π` is the unique irreducible quotient of a standard module `I(P, τ, ν)`,
   parabolically induced from a tempered irreducible `τ` of a standard Levi subgroup `M` twisted
   by a real unramified character `ν` in the positive chamber. Uniqueness of the Langlands data
   gives `(κ ∘ det_M) ⊗ τ ≅ τ`, through a `κ`-intertwiner `B` of `τ`, and `A` is a nonzero
   multiple of the operator induced by `I(B)` on the quotient.
2. The `κ`-twisted trace `tr(I(P, τ, ν)(φ) ∘ I(B))` is a Laurent polynomial in the unramified
   parameter `ν` (every unramified twist of `τ` is again `κ`-stable with the same `B`). For
   imaginary `ν` the induced representation is irreducible and tempered (for `GL_n`), so the
   polynomial vanishes on the unitary torus, hence everywhere.
3. The `κ`-twisted trace of a standard module is the sum of the `κ`-twisted traces of its
   `κ`-stable irreducible subquotients with the induced intertwiners, with leading term `π`.
   Induction along the order on Langlands data gives the vanishing for `π`.
4. An irreducible admissible representation has a space of countable dimension, so it has an
   equivalent model in every universe; `twistedDistribution` is invariant under equivalence
   with transported intertwiner. This passes between `Type uW` and `Type uV`.
