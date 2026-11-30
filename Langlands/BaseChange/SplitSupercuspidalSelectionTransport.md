# The split supercuspidal test function in the coordinates of a splitting

The module `Langlands.BaseChange.SplitSupercuspidalSelectionTransport` defines the proposition
`SplitSupercuspidalTestTransportStatement.{u, v, uW}` and proves it
(`splitSupercuspidalTestTransport`). It carries the Library's `SplitSupercuspidalTestStatement`
(module `Langlands.BaseChange.SplitSupercuspidalSelection`), stated for the model algebra
`F^{l+1}` with the cyclic shift, to an algebra `E` with a splitting `e : E ≃ F^{l+1}`. The intended
case is `E = F_u ⊗_F L` for a cyclic extension `L/F` of number fields and a place `u` with
`IsCyclicShiftSplit F L F_u σ (l + 1)` (module `Langlands.TraceFormula.CyclicFieldGlobalizationStatement`).
That proposition supplies exactly such an `e`, with `σ_u = id ⊗ σ`.

## Statement

Let `F : Type u` be a nonarchimedean local field of characteristic zero and `E : Type v` a
commutative `F`-algebra with its module topology. Let `σ : E ≃ₐ[F] E`, `r l : ℕ` and
`e : E ≃ₐ[F] (Fin (l + 1) → F)` with `e (σ y) = fun i => e y (finRotate (l + 1) i)` for all `y`.
That is, `e(σ y)ᵢ = e(y)_{i+1}`. Then `E` is finite over `F`, and `GL_n(E)`, `n = r + 1`, is
Hausdorff, locally compact and totally disconnected; it carries its Borel σ-algebra.

`SplitSupercuspidalTestTransportStatement` says that there is a Schwartz–Bruhat function `φ` on
`GL_n(E)` such that:

1. Let `ρ₀, …, ρ_l` be irreducible admissible representations of `GL_n(F)` on spaces in
   `Type uW`. Let `Π = tensorPullbackRepresentation n (fun i => (Pi.evalRingHom _ i).comp e) ρ`,
   i.e. `g ↦ ⨂ᵢ ρᵢ(gᵢ)` with `gᵢ` the image of `g` under the coordinate map `E → F^{l+1} → F`.
   If `Π` is admissible, `A` is an isomorphism of `Π` onto `Π^σ`, `μ` is a Haar measure and
   `tr(Π(φ) ∘ A) ≠ 0`, then every `ρᵢ` is supercuspidal (`GeneralLinear.IsSupercuspidal`).
2. For every Haar measure on `GL_n(E)`, the σ-orbital integrals of `φ` vanish at every σ-regular
   element that is not σ-elliptic (`SigmaOrbitalIntegralsVanishOffElliptic`).
3. There is a nonempty open set `U ⊆ GL_n(E)` of σ-elliptic elements with the following property.
   At every `δ ∈ U` the σ-orbital integral `∫ φ(x⁻¹ δ x^σ) dνδ(x)` is nonzero, for every Haar
   measure `μ` on `GL_n(E)`, every right-invariant Haar measure `μδ` on the σ-centralizer and every
   `νδ` compatible with `μ` and `μδ`.

The vanishing of constant terms, item 1 of `SplitSupercuspidalTestStatement`, is not transported.

## Auxiliary results

- `exists_compatible_sigmaOrbitalIntegral_pullback`: let `b : E ≃+* E'` be a bicontinuous ring
  isomorphism with `b ∘ σ = σ' ∘ b`, and `κ = generalLinearRingEquiv b` the entrywise isomorphism
  `GL_n(E) ≃ GL_n(E')`. For every measure `μ` on `GL_n(E)` and every compatible pair `(μδ, νδ)` at
  `δ`, the pushforwards are compatible with `μ.map κ` at `κ δ`. For them, the σ'-orbital integral
  of `φ` at `κ δ` equals the σ-orbital integral of `φ ∘ κ` at `δ`. This uses the Library's
  `twistedCentralizerEquiv`, `twistedOrbitQuotientEquiv`, `isCompatible_map_twistedOrbit` and
  `integrable_and_twistedOrbitalIntegral_map_equiv` (module `Langlands.BaseChange.TwistedOrbitalEquiv`).
- `isSigmaRegular_generalLinearRingEquiv_iff`: if moreover `b` is the identity on `F`, then `κ δ` is
  σ'-regular exactly when `δ` is σ-regular. The proof is that of the Library's
  `isSigmaElliptic_generalLinearRingEquiv_iff`, which uses `generalLinearRingEquiv_isNormAssociated_iff`.

## Proof

Let `φ₀` be the function of `SplitSupercuspidalTestStatement` for `F`, `r`, `l`. Let `b` be the
ring isomorphism underlying `e`, which is a homeomorphism for the module topologies
(`IsModuleTopology.continuous_of_linearMap`). Then `b ∘ σ = splitCyclicShift ∘ b`, and `b` is the
identity on `F` (`e.commutes`). Let `κ = generalLinearRingEquiv b` and `φ = φ₀ ∘ κ`.

1. **Supercuspidal factors.** `Π` is the pullback `Π₀ ∘ κ` of the model representation
   `Π₀ = tensorPullbackRepresentation n (Pi.evalRingHom _) ρ`. `Π₀` is admissible, since
   `Π₀ = Π ∘ κ⁻¹` (`isAdmissible_comp_continuousMulEquiv`). `A` is a σ-intertwiner of `Π₀ ∘ κ`, so
   `SigmaIntertwiner.ofGeneralLinearRingEquiv` makes it an intertwiner of `Π₀` for the cyclic
   shift. By `twistedDistribution_comp_equiv`, `tr(Π(φ) ∘ A) = tr(Π₀(φ₀) ∘ A)` for the Haar measure
   `μ.map κ`. The model statement then gives supercuspidality.
2. **Vanishing off the σ-elliptic set.** Let `δ` be σ-regular and not σ-elliptic. Then `κ δ` is
   σ-regular and not σ-elliptic, by the auxiliary result and `isSigmaElliptic_generalLinearRingEquiv_iff`.
   By `exists_compatible_sigmaOrbitalIntegral_pullback`, the σ-orbital integral of `φ` at `δ` is a
   σ-orbital integral of `φ₀` at `κ δ` for compatible measures, which vanishes by the model
   statement.
3. **The open set.** Take `U = κ⁻¹(U₀)` for the open set `U₀` of the model statement. It is open and
   nonempty, it consists of σ-elliptic elements, and the σ-orbital integrals of `φ` there are
   those of `φ₀` on `U₀`.

## Provenance

This is derived content, a change of coordinates for `SplitSupercuspidalTestStatement`. At a place
`u` of `F` split completely in the cyclic extension, with `σ` acting as the cyclic shift, the local
algebra `F_u ⊗_F L` is identified with `F_u^{l+1}` in this way. This is Henniart–Lemaire,
*Changement de base et induction automorphe pour `GL_n` en caractéristique non nulle*, Mém. SMF 124
(2011), II.2.8, printed pp. 67–69, and II.2.15, printed pp. 76–77; and Arthur–Clozel, *Simple
Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1, §5, printed
pp. 48–49. The test function is used at the auxiliary split places of the globalizations in
Henniart–Lemaire II.6.16, printed pp. 131–132, and Arthur–Clozel, Chapter 1, §6.3, printed
pp. 54–57.
