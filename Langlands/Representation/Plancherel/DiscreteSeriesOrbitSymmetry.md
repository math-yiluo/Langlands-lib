# Contragredient, conjugation and translation on discrete-series twist orbits

Lean module: `Langlands.Representation.Plancherel.DiscreteSeriesOrbitSymmetry`, namespace
`Langlands.Plancherel`.

The module collects general facts about the set `DiscreteSeriesClass A hA μ` of classes of
irreducible admissible representations of a topological group `G` that are square integrable
modulo a central subgroup `A` (for a Haar measure `μ` on `G ⧸ A`), and about its orbits
`discreteSeriesOrbit A hA μ ν ω` under the group `unitaryUnramifiedCharacters ν` of unitary
unramified characters (`Langlands.Representation.Plancherel.DiscreteSeriesOrbits`). They are
the group-theoretic and measure-theoretic part of the orbit comparisons that
`ProperOrbitSymmetryStatement` attaches to Waldspurger (2003), Remarque VIII.2.2: the
contragredient and the twist by a character act on the orbits and preserve the orbit measures,
and the smooth contragredient of a square integrable representation has the same formal degree
and, for a unitary one, is equivalent to the complex conjugate.

## The contragredient on classes

`hcof : CompactOpenCofinal G` is the hypothesis under which the Library defines the smooth
contragredient `SmoothDualClass.contragredient hcof` on classes.

- `SmoothDualClass.contragredient_twist`: `(ω ⊗ χ)^∨ = ω^∨ ⊗ χ⁻¹` on classes, from
  `IrreducibleAdmissibleRep.contragredientTwistIso`.
- `SmoothDualClass.twist_congr`: the twist of a class depends only on the character, not on the
  proof that its kernel is open.
- `isDiscreteSeriesClass_contragredient`: for an inversion-invariant `μ`, the contragredient of
  a discrete-series class is a discrete-series class
  (`IsSquareIntegrableModCentralSubgroup.smoothContragredient`).
- `DiscreteSeriesClass.contragredient` is the resulting map on `DiscreteSeriesClass A hA μ`, with
  `contragredient_val`, `contragredient_discreteSeriesClass` (the class of `π` goes to the class
  of `IrreducibleAdmissibleRep.contragredient hcof π`) and `contragredient_contragredient`
  (it is an involution, by `SmoothDualClass.contragredient_contragredient`).
  `DiscreteSeriesClass.contragredientEquiv` is this involution as a permutation; it is its own
  inverse (`contragredientEquiv_symm`).
- `DiscreteSeriesClass.contragredient_smul`: for a nonarchimedean `G`,
  `(z • ω)^∨ = z⁻¹ • ω^∨` for every unitary unramified character `z`.

## Transport of orbits

Here `X = unitaryUnramifiedCharacters ν` acts on `DS = DiscreteSeriesClass A hA μ`.

- `discreteSeriesStabilizer_unitaryTwist`: classes in one orbit have the same stabilizer (the group
  `X` is commutative).
- `Φ : DS → DS` is a map with `Φ (z • x) = σ z • Φ x` for a monoid endomorphism `σ` of `X`.
  `map_discreteSeriesStabilizer_le`: `σ` carries the stabilizer of `ω` into the stabilizer of
  `Φ ω`.
- `discreteSeriesOrbitTransport`: when `Φ ω` lies in the orbit of `ω'`, `Φ` restricts to a map
  from the orbit of `ω` to the orbit of `ω'`. If `s • ω' = Φ ω`, then in the orbit
  parametrizations `z ↦ z • ω` it is `z ↦ σ(z) s`
  (`discreteSeriesOrbitTransport_orbitMap`, `discreteSeriesOrbitTransport_comp_orbitMap`). It is
  continuous when `σ` is (`continuous_discreteSeriesOrbitTransport`). The orbit map is an open
  quotient map (`isOpenQuotientMap_discreteSeriesOrbitMap`), so continuity can be checked on
  `z ↦ σ(z) s`.
- `discreteSeriesOrbitHomeomorph'`: a permutation `Ψ` of `DS` with `Ψ (z • x) = τ z • Ψ x` for a
  group automorphism `τ` of `X`, continuous with continuous inverse, gives a homeomorphism from
  the orbit of `ω` onto the orbit of `ω'` whenever `Ψ ω` lies in the orbit of `ω'`. The inverse
  is the transport by `Ψ.symm` over `τ.symm`; `discreteSeriesOrbitHomeomorph'_val` says it acts
  by `Ψ` on the underlying classes.
- `discreteSeriesStabilizer_map_equiv`: `τ` maps the stabilizer of `ω` onto the stabilizer of
  `Ψ ω`. `nat_card_discreteSeriesStabilizer_eq`: the stabilizers of `ω` and of `ω'` have the
  same cardinality, as the stabilizer of `ω'` equals that of `Ψ ω` by
  `discreteSeriesStabilizer_unitaryTwist`.
- `measurePreserving_discreteSeriesOrbitTransport`: let the stabilizers of `ω` and `ω'` be
  finite of the same cardinality, `λ` a measure on `X` with `map (z ↦ σ(z) s) λ = λ` where
  `s • ω' = Φ ω`. Then the transport carries `discreteSeriesOrbitMeasure ν A hA μ ω λ` to
  `discreteSeriesOrbitMeasure ν A hA μ ω' λ`. The orbit measure is the image of `λ` under the
  orbit map divided by the cardinality of the stabilizer, so the proof rewrites the transport
  after the orbit map as the orbit map after `z ↦ σ(z) s` and uses the invariance of `λ`.

## Formal degree and the conjugate representation

- `representationFormalDegree_smoothContragredient`: if `ρ` and its smooth contragredient are
  square integrable modulo `A` and irreducible, they have the same formal degree for an
  inversion-invariant `μ`. The proof uses the uniqueness of the formal degree
  (`HarishChandraSchwartz.formalDegree_unique`) for the contragredient. Every smooth functional
  on the contragredient is evaluation at a vector of `ρ`
  (`smoothBidual_surjective_of_compact_cofinal`), and the orthogonality integral of the
  contragredient at such functionals is the orthogonality integral of `ρ` with the roles of
  vectors and functionals exchanged. Pointwise this is the substitution `g ↦ g⁻¹` in the
  integrand together with commutativity of multiplication; the integral formula of `ρ`
  (`orthogonalityIntegral_eq_representationFormalDegree`) then gives the integral formula with
  the degree of `ρ`.
- `conjEquivSmoothContragredient`: for an admissible `ρ` with an invariant positive definite
  Hermitian form `b`, the complex conjugate representation `ConjSpace.rep ρ` is equivalent to
  the smooth contragredient by `v ↦ b(v, -)`. This is `InvariantPositiveForm.smoothDualEquiv`
  read on the conjugate space, which makes it complex linear; it intertwines because `b` is
  invariant (`InvariantPositiveForm.toSmoothDual_apply_action`).

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, Remarque VIII.2.2, whose three
equalities for the contragredient, the complex conjugate and the twists by `χ ∈ Im X(G)` rest on
comparisons of this kind. The orbit measure and the formal degree are the Library's
`discreteSeriesOrbitMeasure` and `representationFormalDegree`.
