# The essential vector and the conductor exponent over p-adic fields

This module, in namespace `Langlands.Conductor`, defines four propositions, with
universe parameters `uF uV`:

- `PadicEssentialVectorStatement`;
- `PadicConductorExponentStatement`;
- `PadicEssentialVectorLevelStatement`;
- `PadicEssentialConductorStatement`, the conjunction of the other three.

It proves none of them.

Each of the first three is the published proposition of the same name without the
prefix `Padic`, in `Langlands.Representation.Conductor.EssentialStatement`
([`EssentialStatement`](EssentialStatement.md)), with one change. The field is the
carrier `K.Carrier` of a p-adic field `K : PadicField.{uF} p` (a finite extension of
`ℚ_p`, for a prime `p`). It carries its canonical topology, valuation and local-field
structure, and it replaces an arbitrary nonarchimedean local field `F`. Everything else
is the same: the binders after the field, in the same order, and the conclusion, with
`K.Carrier` for `F`. No hypothesis is added and no clause is left out.

## Sources

The sources are those of the general statements; [`EssentialStatement`](EssentialStatement.md)
quotes them in detail.

- **H. Jacquet, *A correction to Conducteur des représentations du groupe linéaire*,
  Pacific J. Math. 260 (2012), 515–525**, literature ID
  `jacquet-2012-conductor-correction` (printed page 513 + k is PDF page k).
  Theorem 1, printed page 517: for an irreducible admissible generic representation
  `π` of `G_r(F)` there is `W` in the Whittaker model `𝒲(π; ψ)` with
  `∫_{N_{r-1} \ G_{r-1}} W(diag(g, 1)) W(g; x; ψ̄) |det g|^{s-1/2} dg = ∏_i P_π(q^{-s} x_i)^{-1}`
  for every `(r - 1)`-tuple `x` of nonzero complex numbers. The paragraph after the
  theorem: with the extra condition `W(diag(g h, 1)) = W(diag(g, 1))` for
  `h ∈ G_{r-1}(𝔒_F)`, `W` is unique; it is the essential vector of `π`.
  `PadicEssentialVectorStatement` is this theorem with its uniqueness clause.
- **H. Jacquet, I. I. Piatetski-Shapiro and J. Shalika, *Conducteur des représentations
  du groupe linéaire*, Math. Ann. 256 (1981), 199–214**, literature ID
  `jpss-1981-conductor` (PDF page = printed page − 198). Théorème (5.1), printed page
  211, for `π` irreducible and generic, `ψ` of exponent `0` and `ε_π(X, ψ) = c X^m`:
  (i) `m ≥ 0`; (ii) the essential vector is invariant under `K_r(m)`, and the space of
  vectors fixed by `K_r(m)` has dimension one; (iii) if `a ≥ 0` and `π` has a nonzero
  vector fixed by `K_r(a)`, then `a ≥ m`. `PadicConductorExponentStatement` is
  (i)–(iii); `PadicEssentialVectorLevelStatement` is the first clause of (ii).

Both papers work over an arbitrary nonarchimedean local field. A p-adic field is a
special case. The 1981 existence proof of the essential vector is defective; Jacquet
2012 gives a correct one (printed page 517).

## The statements

Each proposition quantifies first over a prime `p` (with `[Fact p.Prime]`) and a p-adic
field `K : PadicField.{uF} p`. Through `letI` it gives `K.Carrier` three structures from
`K.canonicalTopologicalData` (module `Langlands.LocalField.Canonical`): the topology,
the valuative relation and the `IsNonarchimedeanLocalField` structure. These take the
place of the binders `[Field F] [ValuativeRel F] [TopologicalSpace F]
[IsNonarchimedeanLocalField F]` of the general statements; the field structure of
`K.Carrier` is that of `K`. The published `PadicSphericalLFactorGenerationStatement` and
`SupercuspidalPadicConductorExponentStatement` follow the same convention. Write `𝔒` for
the integer ring of `ValuativeRel.valuation K.Carrier`.

### `PadicEssentialVectorStatement`

Jacquet 2012, Theorem 1 with the uniqueness clause, over `K`. The binders after the
field are those of `EssentialVectorStatement`:

- `n : ℕ`;
- measurable and Borel structures on `GL_{n+1}(K)`, its upper unipotent subgroup and
  `GL_1(K)`, and measurable structures on the quotients
  `LeftUnipotentQuotient n K.Carrier` and `LeftUnipotentQuotient 0 K.Carrier`;
- `q`, `ψ`, `abv`, `ϖ`, `μ` and `h : IsJacquetNormalization q ψ abv ϖ μ`;
- `V : Type uV` and `π : Representation ℂ (GeneralLinear ((n + 1) + 1) K.Carrier) V`
  with `IsGeneric ψ (n + 1) π`;
- `ℓ : glFunctionals ψ (n + 1) π` with `ℓ.val ≠ 0`.

The conclusion: exactly one `w` in `coefficientModel π ℓ` satisfies
`IsEssentialVector h π ℓ w`.

### `PadicConductorExponentStatement`

JPSS 1981, Theorem (5.1)(i)–(iii), over `K`, in every rank `n + 1`. The binders after
the field are those of `ConductorExponentStatement`:

- `T2Space K.Carrier`, `TotallyDisconnectedSpace K.Carrier`, and Borel measurable
  structures on `K.Carrier`, `GL_1(K)`, its unipotent subgroup and
  `LeftUnipotentQuotient 0 K.Carrier`;
- `q` with `q` the residue cardinality of `𝔒`;
- `abv` and `ϖ` with `ϖ` a uniformizer, `abv(ϖ) = q^{-1}` and `abv x = 1` whenever
  `v(x) = 1`;
- `ψ` with `HasIntegerConductor ψ` (JPSS's exponent `0`);
- `ν : AdditiveHaarMeasure K.Carrier` with `IsSelfDual ψ ν`;
- `n`, `V : Type uV` and `π : Representation ℂ (GeneralLinear (n + 1) K.Carrier) V`
  with `IsGeneric ψ n π`.

The conclusion: there are `c : ℂˣ` and `m : ℕ` with
`IsPairEpsilonFactor q ψ abv ν π (rankOneCharacter 1) (c, m)`,
`IsNewvectorConductor π m` and `Module.finrank ℂ (levelFixedVectors π m) = 1`.

The instance binders `T2Space` and `TotallyDisconnectedSpace` stay universally
quantified, as in the general statement and in
`SupercuspidalPadicConductorExponentStatement`. They are propositions about the
canonical topology, so each has at most one value.

### `PadicEssentialVectorLevelStatement`

JPSS 1981, Theorem (5.1)(ii), first clause, over `K`, in rank `n + 2`. The binders after
the field are those of `EssentialVectorLevelStatement`: `T2Space K.Carrier`,
`TotallyDisconnectedSpace K.Carrier`, a Borel structure on `K.Carrier`, then `n`, the
structures and data of `PadicEssentialVectorStatement` together with Borel structures on
the upper unipotent subgroup of `GL_1(K)`, and `ν : AdditiveHaarMeasure K.Carrier` with
`IsSelfDual ψ ν`. For generic `π` of `GL_{n+2}(K)`, nonzero `ℓ`, an essential vector `w`
of the model of `ℓ` and `(c, m)` with
`IsPairEpsilonFactor q ψ abv ν π (rankOneCharacter 1) (c, m)`, the vector `w` lies in
`levelFixedVectors (modelRepresentation π ℓ) m`.

### `PadicEssentialConductorStatement`

The conjunction of the three propositions above, with universe parameters `uF uV`.

## Relation to the general statements

`EssentialVectorStatement`, `ConductorExponentStatement` and
`EssentialVectorLevelStatement` imply the corresponding p-adic propositions: instantiate
the field at `K.Carrier` with its canonical structures. The converse is not claimed.
Over a field of positive characteristic the p-adic propositions say nothing.

The definitions used in the conclusions (`IsEssentialVector`, `IsJacquetNormalization`,
`levelFixedVectors`, `IsNewvectorConductor`, `IsPairEpsilonFactor`, `coefficientModel`,
`modelRepresentation`) are the published ones. The L-factor in `IsEssentialVector` and
the epsilon factor are the JPSS 1983 factors of the pair `π × 1` against the trivial
character of `GL_1`, where the sources use the Godement–Jacquet factors `L(s, π)` and
`ε(s, π, ψ)`. The factor discussion in [`EssentialStatement`](EssentialStatement.md),
"Interpretation and gaps", describes the JPSS factors used by these propositions and the
Godement–Jacquet factors in the original theorems.

In rank one (`n = 0` in `PadicConductorExponentStatement`) the pair epsilon factor of the
character `π` is its Tate epsilon factor. The published
`Langlands.GodementJacquet.localTateConductor` proves Tate's local
functional equation for a continuous character, with epsilon exponent the least level
at which the character is trivial, and
`Langlands.GodementJacquet.tateIsPairEpsilonFactor_of_scalar` transports its coefficient
and exponent to `IsPairEpsilonFactor`. The published
`Langlands.Conductor.conductorExponent_rankOne_of_localTate` combines the two into the
rank-one conclusion.

## Imports

- `Langlands.LocalField.Canonical`: `PadicField` and the canonical topology, valuation
  and local-field structure.
- `Langlands.Representation.Conductor.EssentialStatement`, whose import closure
  supplies the other names used.

## Lean checks

The module compiles with no errors or warnings. `PadicEssentialConductorStatement` was
inspected: it returns `Prop`, has universe parameters `uF uV`, and uses only `propext`,
`Classical.choice` and `Quot.sound`. There is no `sorry` and no new axiom.
