# Twisted traces of σ-stable proper inductions on the σ-elliptic locus (proof)

Module `Langlands.BaseChange.SigmaInducedEllipticVanishingProof`, declaration
`Langlands.BaseChange.sigmaInducedEllipticVanishing`, of type
`Langlands.BaseChange.SigmaInducedEllipticVanishingStatement.{u, v, uW}` (module
`Langlands.BaseChange.SigmaInducedEllipticVanishingStatement`), at all three universe
parameters and with no further hypothesis.

## Statement

For a nonarchimedean local field `F` of characteristic zero and a field `E` that is a cyclic
`F`-algebra of degree `l` with generator `σ`, carrying its module topology, an irreducible admissible representation `τ` of `GL_n(E)` that is isomorphic to
the unnormalized smooth induction, from the standard upper block parabolic `P_B(E)` of a block
shape `B` with at least two blocks, of a smooth σ-stable representation `Ξ` of the Levi product
has `tr(τ(φ) ∘ A) = 0` for every isomorphism `A : τ ≅ τ^σ`, every Haar measure on `GL_n(E)` and
every Schwartz–Bruhat function `φ` vanishing off the σ-elliptic set. The statement's Markdown
gives the full form.

## Proof

1. **Topology.** `E`, with its module topology over `F`, is a nonarchimedean local field for the
   valuative relation `LocalField.FiniteExtension.valuativeRel F E`
   (`LocalField.FiniteExtension.isLocalField_of_isModuleTopology`, module
   `Langlands.LocalField.FiniteExtensionModuleTopology`). Hence the left quotient of `GL_n(E)` by
   `P_B(E)` is compact (`AllField.Parabolic.parabolicQuotientCompact`, module
   `Langlands.AllField.Representation.Parabolic.QuotientCompactProof`).
2. **The induced intertwiner.** Let `ρ` be the induction of `Ξ`, inflated through the Levi
   projection, and `BΞ : Ξ ≅ Ξ^σ` the isomorphism given by `IsLeviSigmaStable`. The entrywise
   action `θ = entrywiseAut σ n` is continuous with continuous inverse, satisfies `θ^l = 1` with
   `l > 0`, preserves `P_B(E)` (`entrywiseAut_mem_parabolic_iff`) and is compatible with the Levi
   projection and `leviAut σ B` (`leviProjection_entrywiseAut`). Let
   `A₀ = TwistedPaleyWiener.inducedSigmaIntertwiner σ B Ξ BΞ : ρ ≅ ρ^σ`, the intertwiner
   `(A₀ s)(g) = BΞ(s(σ⁻¹(g)))`.
3. **Admissibility and irreducibility of `ρ`.** These transfer from `τ` along the given
   equivalence `τ ≅ ρ` (`isAdmissible_of_equiv`,
   `CentralEigenspaceSplitting.isIrreducible_iff_of_equiv`).
4. **Vanishing for `A₀`.** By
   `twistedDistribution_smoothInduced_eq_zero_of_vanishes_on_twistedConjugates` (module
   `Langlands.BaseChange.TwistedCharacter.InducedVanishing`), `tr(ρ(φ) ∘ A₀) = 0` as soon as
   `φ(x⁻¹ p σ(x)) = 0` for every `x ∈ GL_n(E)` and `p ∈ P_B(E)`. No such element is σ-elliptic
   (`not_isSigmaElliptic_twistedConj_parabolic`, module
   `Langlands.BaseChange.SigmaEllipticParabolicSupport`, which uses `2 ≤ B.length`), so the
   σ-elliptic support of `φ` gives these values.
5. **Every `A`.** By `exists_twistedDistribution_eq_smul_of_equiv` (module
   `Langlands.BaseChange.TwistedCharacter.EquivariantLine`), which combines admissible Schur's
   lemma for the irreducible admissible `ρ` with transport along `ρ ≅ τ`, there is `a ∈ ℂ` with
   `twistedDistribution μ τ hτ A = a • twistedDistribution μ ρ hρ A₀`. The right side vanishes at
   `φ` by step 4.

## Provenance

Henniart–Lemaire (2011) obtain this vanishing from the twisted induced-character formula,
II.4.5 (3) (printed pp. 86–88): the twisted character of the induction vanishes outside the
σ-regular elements whose norm class meets the proper Levi subgroup, and they apply it on the
σ-elliptic set in the proof of II.5.8, Lemme (printed p. 106). Arthur–Clozel (1989), Chapter 1,
proof of Lemma 2.11 (printed p. 19), use the same vanishing. The proof here does not use a
character function: it computes the trace directly on compact-open fixed vectors (step 4) and
uses the algebraic fact that twisted conjugates of proper parabolic elements are not σ-elliptic.
