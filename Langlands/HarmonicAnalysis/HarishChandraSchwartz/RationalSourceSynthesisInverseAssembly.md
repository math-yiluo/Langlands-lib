# Théorème VII.2.5 at the source compact from VII.2.1, VII.2.3 and Weyl conjugacy

This module proves the second assertion of Waldspurger's Théorème VII.2.5
(J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, printed
p. 320) at the source compact. Three propositions are hypotheses:

```
rationalSourceSynthesisInverse_of_inputs
    (h1 : RationalSourceInvariantFourierWeylSumStatement)
    (h2 : RationalSourceComponentVanishingStatement)
    (hW : GroupScheme.SemistandardWeylConjugacyCoverageStatement) :
    RationalSourceSynthesisInverseStatement
```

The three hypotheses are:

- `RationalSourceInvariantFourierWeylSumStatement` is Proposition VII.2.1
  (printed p. 317) for the components of invariant families.
- `RationalSourceComponentVanishingStatement` is Corollaire VII.2.3 (printed
  p. 319).
- `GroupScheme.SemistandardWeylConjugacyCoverageStatement` says that two
  semistandard Levi subgroups that are conjugate by a rational point of `G`
  on every test scheme are conjugate by an element of the relative Weyl group.

This module does not prove any of the three. The conclusion
`RationalSourceSynthesisInverseStatement` is the identity
\(\psi_{\kappa(\psi)}[\mathcal O,P]=\psi[\mathcal O,P]\) for every invariant
family `ψ` (`rationalSemistandardThetaInvariantSections C`), every full index
`t = (P, 𝒪)` and every inducing representative of the orbit. Here `κ` is the
synthesis `invariantSynthesis` of VI.3, and `ψ_f` is the Fourier family
`rationalSemistandardFourierFamily` of a Schwartz function `f`.

Waldspurger's proof says only: "Cela résulte des Propositions VII.2.1,
VII.2.2, du Corollaire VII.2.3 et du Lemme VII.1.4." Proposition VII.2.2 serves
the first assertion (κ is an isometry) and the proof of VII.2.3; the second
assertion uses VII.2.1, VII.2.3 and VII.1.4. The module carries out this
proof. Lemma VII.1.4, the covariance of the Fourier family under the Weyl
group, is taken from the Library: `rationalSemistandardFourierCovariance_of_fiberTransport`
applied to `rationalSemistandardFourierFiberTransport`. The count of
Remarque VII.2.4 is also taken from the Library:
`card_association_mul_unquotientedWeight` with the coverage
`semistandardSpectralDynamicCoverage`. The step from Levis conjugate on
rational points to Levis conjugate on every test scheme is
`isRationallyConjugate_of_levisConjugate` in
`RationalSemistandardLeviPointConjugacy`.

## Notation

Fix a Weyl section comparison `C`. Its presentations `C.presentation` define
the constants of VI.3 at the compact `K`. For a semistandard index with Levi
`M` they are as follows:

- `sourceWeight hG C.presentation K hK M` is the synthesis weight
  \(c(G|M)^{-2}\gamma(G|M)^{-1}|W^M|\,|W^G|^{-1}|\mathcal P(M)|^{-1}\).
- `sourceWeylScale hG C.presentation hK M` is the scale
  \(\gamma(G|M)c(G|M)^2\) of VII.2.1.

For full indices `θ`, `t'`:

- `WeylOrbitStabilizer θ` is \(\mathrm{Stab}(\mathcal O,M)=\{s\in W(G|M) : s\mathcal O=\mathcal O\}\)
  of VII.2.4.
- `OrbitWeylTransporters θ t'`: let `M` be the Levi of `θ` and `M'` the Levi
  of `t'`. Take the elements \(s\in W^G\) that carry `M` onto `M'` and the
  orbit of `θ` onto the orbit of `t'`. `OrbitWeylTransporters θ t'` is the set
  of their cosets \(W^{M'}s\), that is, their classes modulo left
  multiplication by \(W^{M'}\). When `M' = M`, these are the classes
  `s ∈ W(G|M)` with \(s\mathcal O=\mathcal O'\), where `O` and `O'` are the
  orbits of `θ` and `t'`.
- `Associated t θ` is the association relation of VII.2.4. Its class is
  `associatedIndices θ`.

For `ψ` and a full index `θ`, `f_θ` denotes the Schwartz packet
`schwartzPacket … θ (rationalSemistandardThetaComponent … θ ψ)` of the
component of `ψ` at `θ`.

## Proof

Fix `ψ`, a full index `t` and an inducing representative `A` of the orbit of
`t`.

**Step 1: the synthesis as a finite sum.** `κ(ψ)` is the weighted sum of the
packets `f_θ` over the finite support of `ψ` (`invariantSynthesis_eq_sum`,
from `invariantSynthesis_apply` and `weightedSynthesis_eq_sum`). Because the
Fourier family is linear, its component at `(t, A)` is
\(\sum_\theta \mathrm{weight}(\theta)\,\psi_{f_\theta}(t)(A)\)
(`fourier_invariantSynthesis_apply`).

**Step 2: one packet through a lift.** Let `n` be a lift (`C.Lift t θ.1`) of
a Weyl class carrying the Levi of `t` to the Levi of `θ`. Let `t'' = C.target
t θ.1 n` be the transported index, which lies on the parabolic of `θ`. Then
`fourier_packet_eq_of_lift` gives

\[
\psi_{f_\theta}(t)(A)=\gamma c^2\,|\mathrm{OrbitWeylTransporters}(\theta,t'')|\,\psi(t)(A).
\]

The proof has three parts. First, apply the fiber comparison of `C` at
`(t, n, A)`. It is injective (`C.fiberComparison_bijective`), so it suffices
to compare the images. Covariance (Lemma VII.1.4) sends the left side to
\(\psi_{f_\theta}(t'')\). Invariance of `ψ` (VI.3, `IsWeylInvariant C`) sends
`ψ(t)(A)` to `ψ(t'')`. Second, `t''` has the Levi of `θ`. Hypothesis `h1`
(VII.2.1) at `θ` and the orbit of `t''` therefore gives
\(\psi_{f_\theta}(t'')=\gamma c^2\sum_{s}\psi(t'')\). The sum runs over
`OrbitWeylTransporters θ t''`. Third, every summand is the same, so the sum
is the number of classes times `ψ(t'')` (`WavePacketPairing.orbitWeylSum_const`).

**Step 3: the coefficient of each packet.** There are three cases.

- If `θ` is associated to `t`, lift the associating Weyl element
  (`C.exists_lift`, `WeylTransports.levi_eq`). The transported index is then
  `θ` itself (`C.target_transports`, `WeylTransports.eq_of_same_parabolic`).
  The classes from `θ` to `θ` are `Stab(O, M)`
  (`orbitWeylTransportersEquiv`), so
  \(\psi_{f_\theta}(t)(A)=\gamma c^2|\mathrm{Stab}(\theta)|\,\psi(t)(A)\)
  (`fourier_packet_eq_of_associated`).
- If `θ` is not associated to `t` but its Levi is conjugate to the Levi of
  `t` by a rational point (`LevisConjugate`), then
  `isRationallyConjugate_of_levisConjugate` gives conjugacy on every test
  scheme. Hypothesis `hW` then gives a relative Weyl element carrying the Levi
  of `t` to that of `θ`. Lift it to `n`. The transported index `t''` is
  associated to `t`. If some class carried `θ` to `t''`, then `θ` would be
  associated to `t''` (`associated_of_orbitWeylTransporters`), hence to `t`.
  So `OrbitWeylTransporters θ t''` is empty and Step 2 gives `0`.
- If the Levis are not conjugate, hypothesis `h2` (VII.2.3) gives `0`.

The last two cases are `fourier_packet_eq_zero_of_not_associated`.

**Step 4: the count.** For every full index `θ`,

\[
\mathrm{weight}(\theta)\cdot\gamma c^2\cdot|\mathrm{Stab}(\theta)|\cdot|\mathrm{associatedIndices}(\theta)|=1
\]

(`sourceWeight_mul_sourceWeylScale_mul_card`). By
`card_association_mul_unquotientedWeight`, the product of
`|associatedIndices θ|` and the weight is the association weight
\(c^{-2}\gamma^{-1}|\mathrm{Stab}(\theta)|^{-1}\) of VII.2.4. The constants
`c`, `γ` and `|Stab(θ)|` are positive (`SourceConstants.cReal_pos`,
`SourceConstants.gammaReal_pos`, `card_weylOrbitStabilizer_pos`). Thus the
term of `θ` in Step 1 is \(|\mathrm{associatedIndices}(\theta)|^{-1}\psi(t)(A)\)
when `θ` is associated to `t`, and `0` otherwise. This is the rewriting of `κ`
in Remarque VII.2.4.

**Step 5: summing over the association class.** If `ψ(t)(A) = 0`, every term
vanishes. Otherwise every `θ` associated to `t` has `ψ(θ) ≠ 0`
(`ne_zero_of_associated`), by invariance and injectivity of the fiber
comparison. So the support of `ψ` contains the whole class of `t`. Associated
indices have the same class (`associatedIndices_eq_of_associated`). The sum of
the coefficients is therefore \(|\mathrm{associatedIndices}(t)|\cdot
|\mathrm{associatedIndices}(t)|^{-1}=1\). This is
`fourier_invariantSynthesis_eq`.

**The premises of the target.** `rationalSourceSynthesisInverse_of_inputs`
derives the inputs of `fourier_invariantSynthesis_eq` from the premises of
`RationalSourceSynthesisInverseStatement`:

- Component Schwartz membership comes from Schwartz membership of the
  synthesis
  (`SynthesisIsometry.componentSchwartzMembership_of_schwartzMembership`).
- The ambient Haar measure giving `K` mass one is right invariant
  (`SynthesisInverse.sourceHaar_isMulRightInvariant`). `G(F)` is second
  countable (`rationalPoint_secondCountableTopology`), so this measure is also
  inversion invariant (`Langlands.isInvInvariant_of_isMulRightInvariant`).
- The compact data use `K` (`hd`) and the quotient measures are the source
  quotient Haar measures. Together these give
  `SourceMeasure.IntrinsicQuotientNormalization a mu d`. With it, Lemma VII.1.4
  and `isWeylInvariant_iff` give `IsWeylInvariant C` for the Fourier family of
  every Schwartz function.
- Hypothesis `h2` is applied at `C.presentation` with the density premises
  `DensityNonnegative` and `DensityPositiveDense` of the target and with the
  source compact data `⟨hspecial, hd, hQ⟩`.

## Declarations

| Declaration | Statement |
| --- | --- |
| `WavePacketPairing.orbitWeylSum_const` | An orbit Weyl sum of a constant term `x` is `Nat.card (OrbitWeylTransporters t t') • x`. |
| `card_orbitWeylTransporters_self` | `Nat.card (OrbitWeylTransporters t t) = Nat.card (WeylOrbitStabilizer t)`. |
| `associated_of_orbitWeylTransporters` | An element of `OrbitWeylTransporters t t'` makes `t` and `t'` associated. |
| `coe_finset_sum` | Evaluation of a finite sum in `RationalSchwartzSpace` is the sum of evaluations. |
| `invariantSynthesis_eq_sum` | `κ(ψ)` is the sum over the support of `ψ` of `sourceWeight θ • f_θ`. |
| `fourier_invariantSynthesis_apply` | The Fourier family of `κ(ψ)` at `(t, A)` is the weighted sum of the Fourier families of the `f_θ` at `(t, A)`. |
| `associatedIndices_eq_of_associated` | Associated full indices have the same association class. |
| `sourceWeight_mul_sourceWeylScale_mul_card` | weight · `sourceWeylScale` · `|Stab(θ)|` · `|associatedIndices θ|` = 1. |
| `fourier_packet_eq_of_lift` | Step 2, given covariance and VII.2.1 as hypotheses. |
| `fourier_packet_eq_of_associated` | The coefficient `γc²·|Stab(θ)|` at associated indices. |
| `fourier_packet_eq_zero_of_not_associated` | The coefficient `0` at non-associated indices, given VII.2.3 and Weyl conjugacy coverage. |
| `ne_zero_of_associated` | An invariant family nonzero at `(t, A)` is nonzero at every index associated to `t`. |
| `fourier_invariantSynthesis_eq` | The identity `ψ_{κ(ψ)}(t)(A) = ψ(t)(A)`, given covariance, VII.2.1, VII.2.3 and Weyl conjugacy coverage. |
| `rationalSourceSynthesisInverse_of_inputs` | `RationalSourceSynthesisInverseStatement` from the three hypotheses above. |

All declarations are in the namespace
`Langlands.HarishChandraSchwartz.RationalSemistandard.SourceSynthesisInverse`.
