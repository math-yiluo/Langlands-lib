# Twisted traces of σ-stable supercuspidals are detected on the σ-elliptic set

The module `Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishing` proves
`TwistedSupercuspidalEllipticNonvanishingStatement` (module
`Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishingStatement`) by the theorem
`twistedSupercuspidalEllipticNonvanishing`. Its type is exactly
`TwistedSupercuspidalEllipticNonvanishingStatement.{u, v, uW}`, and the three universe parameters
are free: the field `F`, the field `E` and the representation space `W` vary independently. The
module also proves the auxiliary theorem `exists_cuspForm_twistedDistribution_ne_zero`.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero. Let `E` be a field that is a
cyclic `F`-algebra of degree `l` with generator `σ`, with its module topology, and let `0 < n`.
Take an irreducible supercuspidal representation `τ` of `GL_n(E)`, an isomorphism `A` of `τ` onto
its σ-conjugate `τ^σ`, and a Haar measure `μ` on `GL_n(E)` (Borel σ-algebra). Then some
Schwartz–Bruhat function `φ` supported in the σ-elliptic set has `tr(τ(φ) ∘ A) ≠ 0`.

## Auxiliary theorem: a cusp form with nonzero twisted trace

`exists_cuspForm_twistedDistribution_ne_zero`: let `K` be a nonarchimedean local field (any
characteristic), `0 < n`, `GL_n(K)` Hausdorff, locally compact and totally disconnected with a
Borel σ-algebra, and `μ` a Haar measure on it. Let `π` be an irreducible supercuspidal
representation of `GL_n(K)` on `V`, and `A` any linear automorphism of `V`. Then some
`f : SchwartzBruhat (GeneralLinear n K)` has `HasVanishingConstantTerms f` and
`twistedDistribution μ π hπ.1 A f ≠ 0`, that is, `tr(π(f) ∘ A) ≠ 0`. No compatibility between
`A` and `π` is needed.

The proof uses the cut-off matrix coefficients of the modules
`Langlands.BaseChange.SupercuspidalCutoffCoefficient`,
`Langlands.BaseChange.SupercuspidalCutoffTraces` and
`Langlands.BaseChange.SupercuspidalCutoffPseudoCoefficient` (namespace
`SupercuspidalCutoff`).

1. `π` has a central character `χ` (`admissibleSchur_centralCharacter`), and `V` is nontrivial
   because `π` is irreducible. Choose `s ≠ 0` in `V` and a smooth linear form `ℓ₀` with
   `ℓ₀(s) ≠ 0` (`CompactCoefficientSemisimplicity.exists_smooth_dual_separating`).
2. Let `ℓ = formDual π ℓ₀ χ μ hn hπ hℓ₀ s`, the linear form `B(·, s)` of the positive Hermitian
   form `B` built there. It is smooth (`isSmoothVector_formDual`). For `x ∈ V`, write
   `f_x = cutoff π ℓ hn hπ hℓ x`, the coefficient `g ↦ 1[0 ≤ ord det g < n] ℓ(π(g⁻¹) x)`.
3. By `exists_integratedAction_cutoff_self` there is a function `c` on `V` with
   `π(f_x) w = c(w) x` for all `x` and `w`. Moreover `c(s) ≠ 0`: by
   `Hecke.integratedAction_dual`, `ℓ(π(f_s) s) = ∫ f_s(g) ℓ(π(g) s) dμ(g)`, which is nonzero by
   `integral_cutoff_formDual_ne_zero`. If `c(s)` were `0`, the left side would be `ℓ(0) = 0`.
4. Put `x = A⁻¹ s` and `f = f_x`. Then `f` has vanishing constant terms
   (`hasVanishingConstantTerms_cutoff`). The finite-rank operator `π(f) ∘ A` maps `V` into the
   line `ℂ x`. By `FiniteRankEnd.trace_eq_subspace`, its trace equals the trace of its
   restriction to `ℂ x`, which is multiplication by `c(s)`, since
   `π(f)(A(t x)) = t π(f) s = t c(s) x`. Hence `tr(π(f) ∘ A) = c(s) ≠ 0`.

## Proof of the theorem

Fix `F`, `E`, `σ`, `l`, `n`, `τ`, `A` and `μ` as in the statement; write `θ` for the entrywise
action of `σ` on `GL_n(E)` (`entrywiseAut σ n`).

1. *A cusp form.* With the valuative relation `LocalField.FiniteExtension.valuativeRel F E`, the
   field `E` with its module topology is a nonarchimedean local field
   (`LocalField.FiniteExtension.isLocalField_of_isModuleTopology`, module
   `Langlands.LocalField.FiniteExtensionModuleTopology`). The auxiliary theorem at `K = E`, with
   the linear equivalence underlying `A`, gives a Schwartz–Bruhat function `φ₀` on `GL_n(E)` with
   vanishing constant terms and `tr(τ(φ₀) ∘ A) ≠ 0`.
2. *Its σ-orbital integrals vanish at σ-regular elements off the σ-elliptic set.* This is
   `cuspFormSigmaOrbitalVanishing` (module `Langlands.BaseChange.CuspFormSigmaOrbitalVanishing`).
   For every σ-regular `δ` that is not σ-elliptic, every right Haar measure on the σ-centralizer
   of `δ` and every compatible quotient measure, the σ-orbital integral of `φ₀` at `δ` is `0`.
   At σ-singular elements the σ-orbital integrals of `φ₀` need not vanish. For example, take
   `E = F`, `σ = 1`, `n = 2` and `A = id`. Then `φ₀ = f_s` and `φ₀(1) = B(s, s) > 0`. The identity
   is singular, and with the Haar measure `μ` on its centralizer `GL_2(F)` and the unit mass on
   the one-point quotient, its orbital integral is `φ₀(1) ≠ 0`. The argument below uses
   σ-orbital integrals only at σ-regular elements.
3. *The twisted character.* `twistedCharacterLocalIntegrability` (module
   `Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof`) gives a function `Θ` on
   `GL_n(E)`. For every Haar measure, `Θ` is locally integrable and represents the twisted
   distribution: `tr(τ(φ) ∘ A) = ∫ φ Θ dμ`. Near every σ-regular `δ` the twisted distribution has
   the local value `Θ(δ)` (`IsTwistedCharacterFunction.hasTwistedCharacterValue`).
4. *σ-conjugation invariance.* σ-regularity is preserved by σ-conjugation
   (`IsNormAssociated.twistedConj`). Since `A ∘ τ(g) = τ(θ g) ∘ A`, the local value at
   `x⁻¹ δ θ(x)` equals the local value at `δ` (`HasTwistedCharacterValue.twistedConj`), and local
   values are unique (`HasTwistedCharacterValue.unique`). Hence `Θ(x⁻¹ δ θ(x)) = Θ(δ)` for all
   σ-regular `δ` and all `x`.
5. *Case `Θ(δ) ≠ 0` at some σ-elliptic `δ`.* A σ-elliptic element is σ-regular, and the
   σ-elliptic set is open (`isOpen_setOf_isSigmaElliptic`, module
   `Langlands.BaseChange.EllipticLocusClopen`). `exists_support_subset_ne_zero_of_hasLocalValue`
   (module `Langlands.BaseChange.TwistedTraceRegularNonvanishingReduction`) gives a
   Schwartz–Bruhat function `φ` supported in the σ-elliptic set with `tr(τ(φ) ∘ A) ≠ 0`. It is
   the indicator function of a compact open neighbourhood of `δ` on which the twisted
   distribution is `Θ(δ)` times Haar measure.
6. *Case `Θ = 0` on the σ-elliptic set: impossible.* The function `φ₀ Θ` is integrable, because
   `Θ` is locally integrable and `φ₀` is continuous with compact support. At a σ-regular `δ`, the
   invariance in step 4 gives that the σ-orbital integral of `φ₀ Θ` is `Θ(δ)` times that of
   `φ₀`. This is `0` in both cases: `Θ(δ) = 0` if `δ` is σ-elliptic, and the σ-orbital integral
   of `φ₀` vanishes by step 2 otherwise. By `integral_eq_zero_of_sigmaOrbitalIntegral_eq_zero`
   (module `Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingReduction`), which compares
   `φ₀ Θ` with the zero function on `GL_n(F)` through the Library's integration formula for
   concordant functions (`concordantIntegrableIntegralEquality`),
   `tr(τ(φ₀) ∘ A) = ∫ φ₀ Θ dμ = 0`. This contradicts step 1.

Steps 3–6 follow the proof of the Library's `sigmaDiscreteEllipticNonvanishingReduction`, with the
cut-off coefficient `φ₀` in place of a twisted pseudo-coefficient. The proof uses no
σ-discreteness, temperedness or unramified twist of `τ`, and only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`. Every input is a theorem of the Library.

## Sources

- Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Math. Studies 120 (1989), source ID `arthur-clozel-1989-base-change`, Chapter 1,
  Lemma 2.12(i) and its proof, printed p. 19: for a pseudo-coefficient `φ` of a σ-discrete `Π`,
  `1 = tr(Π(φ) I_σ) = ∫ Θ_{Π,σ}(g) φ(g) dg`. The twisted orbital integrals of `φ` vanish at the
  σ-regular elements that are not σ-elliptic, so `Θ_{Π,σ}` cannot vanish identically on the
  σ-elliptic set. Proposition 2.2, printed
  pp. 11–12: the twisted character is a locally integrable function, locally constant near
  σ-regular elements.
- The proof here keeps that argument. For a supercuspidal `τ` it uses a cut-off matrix
  coefficient instead of a pseudo-coefficient: only `tr(τ(φ₀) ∘ A) ≠ 0` and the vanishing of the
  σ-orbital integrals at the σ-regular elements that are not σ-elliptic are needed, and a cusp
  form has the second property.
  The cut-off coefficients follow Kazhdan, *Cuspidal geometry of p-adic groups* (1986), source
  ID `kazhdan-1986-cuspidal-geometry`, §5, Proposition 3 and its proof (printed p. 28), as
  described on the Markdown pages of the cut-off modules.
- Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique
  non nulle*, Mém. SMF 124 (2011), II.2.8, printed pp. 67–69: twisted characters and their local
  constancy on the σ-regular set. II.5.14, Corollary 2, printed p. 117: the parallel pointwise
  nonvanishing for σ-discrete representations.
