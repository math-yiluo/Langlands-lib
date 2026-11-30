# Levi tensor traces of test functions killing properly induced twisted traces

The module `Langlands.BaseChange.ProperInducedTraceBridge` passes from a hypothesis on
properly induced twisted traces to a vanishing statement on a standard Levi product. The
hypothesis has the form of the one in `Langlands.BaseChange.ProperInducedVanishingOrbitalStatement`,
but the module neither imports nor uses that statement. Let `φ` be a Schwartz–Bruhat function on `G = GL_n(E)`. Suppose the
twisted trace of `φ` vanishes on every irreducible unnormalized induction
`Ind_B(Ξ) = Induction.smoothInduced (B.parabolic E) (Ξ.comp (B.leviProjection E))`. Here `Ξ`
runs over the irreducible admissible σ-stable representations of `M = B.Levi E` with carrier
in `Type uW`, and the trace is taken for every σ-intertwiner of `Ind_B(Ξ)`. Then for
irreducible admissible tempered blocks `P_i` with σ-intertwiners `A_i`, the twisted trace of
`P_1 ⊗ ⋯ ⊗ P_r` for `A_1 ⊗ ⋯ ⊗ A_r` vanishes at the normalized twisted constant term
`φ_{P,σ} = normalizedTwistedParabolicConstantTerm E B σ φ`, for every Haar measure on `M`.
This is the character-descent step in two sources. Arthur–Clozel 1989, Chapter 1, proof
of Lemma 2.12 (ii) (printed p. 19), invoke the descent argument of the proof of
Proposition 2.7 directly: the twisted trace of the test function vanishes on every
σ-stable representation properly induced from a σ-stable one, and so its twisted orbital
integrals vanish at the elements with non-elliptic norm. Henniart–Lemaire 2011, II.5.14,
proof of Proposition 2 (2) (printed pp. 116–117), use the step inside an argument by
contradiction. They start from a nonzero twisted orbital integral at a σ-regular element
that is not σ-elliptic and obtain a tempered σ-representation of a Levi subgroup whose
trace at the twisted constant term is nonzero. The descent formula for twisted characters,
II.4.5 (2), then makes the trace of its parabolic induction nonzero, which contradicts the
vanishing on properly induced representations.

## Declarations

- `twistedDistribution_eq_zero_of_isHaarMeasure`: on a second-countable totally disconnected
  locally compact group, if a twisted trace vanishes for one Haar measure, it vanishes for
  every Haar measure. Write `μ = c • ν` (`Measure.isMulLeftInvariant_eq_smul`). The
  integrated action for `μ` is `c` times the one for `ν`, as one checks against every linear
  functional with `Hecke.integratedAction_dual` and `integral_smul_nnreal_measure`. The
  finite-rank trace is linear, so the twisted trace also scales by `c`.
- `isIrreducible_normalizedProductInduced_of_isTemperedRep`: over a nonarchimedean local
  field `E` of characteristic zero, the normalized product induction
  `(LocalFieldData.ofInstances E).normalizedProductInduced B P` of irreducible tempered
  blocks `P_i` (`IsTemperedRep`) is irreducible. The proof gives `E` its same-carrier `p`-adic
  presentation `CharZeroLocalField.padicField E` with `CharZeroLocalField.topologicalData E`.
  It lifts the block carriers to `Type (max uW v)` (`SmoothRep.universeLift`). Each lifted
  block is unitarizable by `glTemperedUnitarity`, through `isTemperedRep_iff_isTempered`.
  Bernstein's theorem `Classification.bernsteinUnitaryProductIrreducibility` makes the
  product irreducible. The block equivalences `universeLiftEquiv` induce an equivalence
  `normalizedProductInducedEquiv` that transports irreducibility back. The normalized
  products for `LocalFieldData.ofInstances E` and for the `p`-adic presentation agree
  definitionally.
- `ambientRadicalHaar`, `ambientRadicalHaar_integral`, `integral_ambientRadicalHaar`: the Haar
  measure on the ambient unipotent subgroup `B.unipotentSubgroup E` obtained by transporting
  `standardRadicalHaar E B` along `B.unipotentAmbientEquivContinuous E`. It gives
  `U ∩ GL_n(𝒪_E)` volume one, and integrals against it are integrals over the radical of the
  parabolic.
- `normalizedTwistedParabolicConstantTerm_apply_ambient`: the value of `φ_{P,σ}` at `x` is
  `δ_P(x)^{1/2} ∫_U ∫_K φ(k⁻¹ x u σ(k)) dk du`, with the radical integral over
  `B.unipotentSubgroup E` against `ambientRadicalHaar`. This is the shape of the test
  function in `TwistedVanDijkStatement`.
- `twistedDistribution_blockTensor_constantTerm_eq_zero`: the vanishing statement above, for
  a cyclic `F`-algebra `E` (`IsCyclicAlgebra σ l`) with its module topology over a
  nonarchimedean local field `F` of characteristic zero, every block shape `B` and every Haar
  measure `μ` on `GL_n(E)`.

## Proof of the main theorem

Put `Ξ = δ_P^{1/2} ⊗ (P_1 ⊗ ⋯ ⊗ P_r)`, the twist of `B.blockTensor P` by
`(LocalFieldData.ofInstances E).leviHalfModulus B`. Its carrier is the tensor product of the
block carriers, again in `Type uW`. Then `Ind_B(Ξ)` is definitionally the normalized product
induction `normalizedProductInduced B P`. The inputs of the hypothesis are supplied as follows:

1. `Ξ` is admissible by `FiniteTensor.isAdmissible_external` and `isAdmissible_twist_iff`
   (the half modulus has open kernel, `isOpen_ker_leviHalfModulus`).
2. `Ξ` is irreducible by `isIrreducible_twist_iff` and `FiniteTensor.isIrreducible_external`.
   The scalar self-intertwiners required there come from Schur's lemma for irreducible
   admissible representations, `admissibleSchur_scalarEndomorphism`.
3. `Ξ` is σ-stable: the half modulus is σ-invariant (`leviModulus_leviAut`), so
   `twistTwistedIntertwiner` turns `leviTensorIntertwiner σ B A` into an isomorphism of `Ξ`
   with its σ-conjugate.
4. `Ind_B(Ξ)` is irreducible by `isIrreducible_normalizedProductInduced_of_isTemperedRep`.
5. `Ind_B(Ξ)` is admissible by `isAdmissible_normalizedProductInduced`, and the σ-intertwiner
   is `inducedSigmaIntertwiner σ B A`.

The hypothesis then gives the vanishing of the twisted trace of the normalized induction at
`φ` for the given Haar measure `μ`. By `twistedDistribution_eq_zero_of_isHaarMeasure` it also
vanishes for the Haar measure `μ_G` of `Measure.haarMeasure` normalized by
`μ_G(GL_n(𝒪_E)) = 1`. Next, `TwistedVanDijk.twistedVanDijk` is applied with this `μ_G`, with
the Haar measure on `M` giving `∏_i GL_{n_i}(𝒪_E)` volume one, with `ambientRadicalHaar` and
with `standardCompactHaar`. Its test-function hypothesis is
`normalizedTwistedParabolicConstantTerm_apply_ambient`. It identifies the vanishing trace with
the twisted trace of `P_1 ⊗ ⋯ ⊗ P_r` at `φ_{P,σ}`. A second application of
`twistedDistribution_eq_zero_of_isHaarMeasure` passes to an arbitrary Haar measure on `M`.

## Sources

- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011): II.4.5 (2) (printed pp. 86–88) and
  II.5.14, proof of Proposition 2 (2) (printed pp. 116–117).
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula*, Annals of Mathematics Studies 120 (1989): Chapter 1, proof of Lemma 2.12
  (ii) (printed p. 19).
- The irreducibility of the induction of tempered representations used there (A. V.
  Zelevinsky, Ann. Sci. ÉNS 13 (1980), Theorem 9.7) is obtained here from Bernstein's
  theorem on unitary products and the unitarizability of irreducible tempered
  representations, as cited above.
