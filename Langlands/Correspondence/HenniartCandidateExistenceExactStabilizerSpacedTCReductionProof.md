# Candidate existence from the spaced exact-stabilizer inputs

The theorem `Langlands.Henniart.candidateExistenceExactStabilizerSpacedTCReduction`
(module `Langlands.Correspondence.HenniartCandidateExistenceExactStabilizerSpacedTCReductionProof`)
has type

```lean
CandidateExistenceExactStabilizerSpacedTCReductionStatement.{uK, uW, uP, uE, uQ}
```

with all five universe levels independent. It assumes the four hypotheses of
the statement: the spaced exact-stabilizer form of Harris's Proposition 4.8 and
the totally complex supercuspidal induction, certified pole comparison and
composite-map propositions. The local relative class formation that the
candidate-map construction needs is the Library theorem
`ClassFieldTheory.Local.localRelativeClassFormation` at universe `0`. The
axioms reported for the theorem are `propext`, `Classical.choice` and
`Quot.sound`.
[Target statement](HenniartCandidateExistenceExactStabilizerSpacedTCReductionStatement.md),
[Local relative class formation](../ClassFieldTheory/Local/LocalRelativeClassFormationProof.md)

## Implemented proof

The private theorem `relativeGaloisGlobalization_of_spaced` proves
`RelativeGaloisGlobalizationTC.{uK, uQ, uW, uP}` from the Proposition 4.8 and
induction hypotheses (steps 1–4). The main theorem passes this globalization,
`localRelativeClassFormation` and the pole-comparison and composite-map
hypotheses to `candidateExistence_of_relativeGaloisGlobalizationTC` (step 5).

1. **A finite Galois bound.** Fix an arithmetic class family `c`, a p-adic
   field `K` and a homomorphism `q` from the absolute Galois group of `K` to a
   finite group. `exists_open_normal_le` gives an open normal subgroup `U` of
   the absolute Galois group whose preimage in the Weil group of `K` lies in
   the closed kernel `factoringKernelClosure K q`. Its fixed field `B` is a
   finite Galois extension of `K` with
   `weilSubgroup K B ≤ factoringKernelClosure K q`.

2. **One CM base for all intermediate fields.** `henniartHarrisDatumSpaced`
   applied to `B/K` gives a CM number field `F`, a finite place `v` of `F` and a
   bicontinuous isomorphism `ι` from the completion `F_v` to `K`. For every
   intermediate field `D` of `B/K`, every normalized reciprocity family and
   every prescription on valuation-ring units, it also gives a CM inducing field
   with a paired-place configuration over `F`. The configuration's place over
   `F` is `v`, compatibly with `ι`, and the data satisfy the spaced Proposition
   4.8 conditions. The proof fixes the normalized reciprocity family from
   `LocalClassField.commonClosureReciprocityExistence` and the trivial unit
   prescription, and keeps the fields, configurations and compatibilities. The
   characters of the datum are discarded: step 4 builds new ones from the
   actual Brauer characters. The datum for `B` itself gives
   `Harris.HasEvenRealDegree F`, and the configuration's place list gives
   `residuePrime v = p`. Then `ι` becomes the `ℚ_p`-isomorphism
   `f : K ≃ F_v` (`completionAlgEquivOfContinuous`), and
   `completionWeilTransportEquiv` gives the topological isomorphism `T` of
   Weil groups from `W_K` to `W_{F_v}`. The inducing fields, one for each
   intermediate field of `B/K`, form a finite family. `familyGaloisOverfield`
   gives a number field `L`, Galois over `F`, into which each of them embeds
   over `F`. The globalization's witness is `(F, L, v, f)`, and `F` is totally
   complex because it is CM.
   [Spaced CM realization](../Global/Arithmetic/HenniartHarrisDatumSpacedProof.md),
   [Common Galois overfield](../ClassFieldTheory/Global/FamilyGaloisOverfield.md)

3. **Transport of the Brauer span.** Let `V` be the image of
   `weilImage F L c v` under exact realization of unitary classes at `F_v`
   followed by restriction along `T`. Then `realizeExact_includeUnitary_mem_of_induced`
   reduces "every class of `unitaryFiniteFactoringSupported K q` has its exact
   realization in `V`" to a statement about inductions. Its hypothesis
   ranges over every intermediate field `B'` of `B/K`, every finite extension
   `A` of `F_v` with `T⁻¹(W_A) = W_{B'}` and every modulus-one character `η`
   of `W_A`. It asks that the restriction along `T` of the exact class of
   `Ind_{W_A}^{W_{F_v}} η` lie in `V`. Inside that lemma,
   `realizeExact_includeUnitary_mem_map_span` applies Brauer's induction
   theorem on the side of `F_v`. It writes the exact class of each such
   unitary class as the restriction along `T` of an integral combination of
   inductions of characters from Weil subgroups containing the transported
   kernel. Because `weilSubgroup K B` lies in the kernel, the Galois
   correspondence for `B/K` identifies each of these subgroups, pulled back by
   `T`, with `W_{B'}` for an intermediate field `B'`. Characters trivial on the
   finite-index kernel have modulus one. This is the Brauer step of
   Henniart (2000), §3.7, carried out over `F_v` and transported to `K` along
   `T`.
   [Prescribed Brauer span](../Global/Arithmetic/HenniartPrescribedBrauerSpan.md)

4. **Realizing each induction.** Fix `B'`, `A` and `η` as in step 3. The
   theorem `exists_regularHeckeInduction_datum_at` takes the Proposition 4.8
   hypothesis, the character realization
   `harrisDatumCharacterRealizationExactStabilizerSpaced`, the configuration
   of `B'` from step 2 and the even real degree. It gives the following data:
   - a place `u` of the inducing field `D_{B'}`, the only one above `v`;
   - a conjugate-inverse, relatively regular Hecke character `ξ` of `D_{B'}`
     with a spaced exact-stabilizer Proposition 4.8 datum;
   - a cuspidal weak automorphic induction `π` of `ξ`;
   - a geometric reciprocity candidate at `u`;
   - a complex number `z` of modulus one.

   The twist by the unramified character of `z` of the induction from the Weil
   group at `u` of the character of `ξ_u` equals `Ind_{W_A}^{W_{F_v}} η`.
   Because `D_{B'}` embeds into `L` over `F`,
   `Numerical.exists_weilImage_realizeExact_monomialTC` applies with the
   induction hypothesis. It gives `y ∈ weilImage F L c v` whose exact
   realization is that twisted induction. Restriction along `T` of this
   equality gives the membership required in step 3.
   [Regular Hecke induction](../Global/Arithmetic/HenniartRegularHeckeInductionDatum.md),
   [Monomial globalization](HenniartCyclicComparisonAssemblyTC.md)

5. **The candidate.** `candidateExistence_of_relativeGaloisGlobalizationTC`
   builds an arithmetic class family from local relative class formation and
   the global fundamental classes, and applies the globalization to it. With
   the standard nontrivial additive character at `v`, the certified pole
   comparisons give, through `relativePolePairing`, a generated positive
   isometry between the relative Weil and automorphic images. The candidate is
   `henniartCompositeMap`, which transports this isometry along the lattice
   identifications induced by `f`. The composite-map hypothesis gives its
   `HenniartProperties`. For each unitary class supported on classes
   factoring through `q`, the globalization supplies a preimage, and
   `continuousRestrict_completionWeilTransport_eq_iff` places the class in the
   domain of the candidate.
   [Candidate map construction](HenniartCandidateExistenceExactStabilizerTCReductionProof.md)

## Source of the spacing and of the other auxiliary conditions

- *Spacing.* Henniart (2000), §3.6, Lemme 3 (p. 451), builds the global
  character from integers `q_v` that are only required to be distinct. Lemme 1
  (§3.5, p. 450) multiplies them by a positive integer, and the finite-order
  character of Lemme 2 (§3.6) is trivial at the complex places. Choosing the
  `q_v` at distance at least two therefore keeps the infinity weights at
  distance at least two. The character realization
  `harrisDatumCharacterRealizationExactStabilizerSpaced`, which step 4 passes
  to `exists_regularHeckeInduction_datum_at`, makes this choice in four steps.
  1. It starts from the prescribed anticyclotomic infinity type
     `2 · regularWeights`, whose weights above each embedding are distinct.
  2. `cmRegularUnitPrescription` realizes a positive multiple of it, as in
     Lemme 1. The result is a conjugate-inverse Hecke character `X` of
     infinity type `m · (2 · regularWeights)` with `m > 0`. For two distinct
     places of the inducing field above one complex place of the base, the
     weights of `X` differ by `2 · d` with `d ≠ 0`, hence by at least two.
  3. The inducing character actually used is `ξ = X * ψ`. The factor `ψ` is
     trivial when the degree of the inducing field over the base is odd. When
     that degree is even, `ψ` is the conjugate-inverse character of weight
     one given by `cmHalfWeightCharacter`. Its infinity component, multiplied
     by the product of the complex absolute values, is the character of the
     infinity type `halfWeights`; the type `halfWeights` describes `ψ` only
     after this twist. So `ψ` is algebraic after one twist by the norm, and by
     `isAlgebraicAfterTwist_one_of_types` so is `ξ`, with algebraic type
     `m · (2 · regularWeights) + halfWeights`. This corrects the parity of
     the algebraic type, which is the parity issue of Henniart (2001), §5.6
     (p. 179).
  4. The infinity components of `ψ` at places above one complex place of the
     base have equal pullbacks to the completion of the base there. So `ψ`
     does not change the ratio of two such components of `X`, and
     `Harris.isRelativelySpaced_of_weights` gives the spacing of `ξ` required
     by the datum.

  The gap matches the regular-highest-weight
  hypothesis of the Library's form of the theorem with multiplicity recalled
  in Henniart (2001), §5.5 (pp. 178–179), where regularity at infinity is
  hypothesis (ii). The gap itself is the Library's choice and is not taken
  from either source.
  [Spaced exact-stabilizer characters](../Global/Arithmetic/HenniartHarrisDatumExactStabilizerSpacedProof.md)
- *Even real degree.* Henniart (2000), §3.3 (p. 449), and Henniart (2001),
  §5.1 (p. 177), adjoin a real quadratic field in which `p` splits. The
  maximal totally real subfield of the CM base then has even degree.
  `henniartHarrisDatumSpaced` records this as `Harris.HasEvenRealDegree`, and
  step 2 reads it off the datum for `B`.
- *Exact stabilizer.* Henniart (2000), §3.4, condition 3) (p. 449), prescribes
  the stabilizer of the auxiliary character on valuation-ring units. As
  explained in the statement's page, this implies the full-character
  condition (4.12) of Harris (1998), p. 204. The spaced induction datum used
  in step 4 carries that full-character condition through
  `HasExactWeilStabilizer`.

The construction as a whole is the single-field argument of Henniart (2000),
Théorème 3.1 and §§3.3–3.8 (pp. 448–451). Steps 1–4 are §§3.3–3.7. Section
3.4 quotes the theorem of Harris (1998), §4, which the Library states as
Proposition 4.8 (p. 201). Step 5 is
the pairing of §2.8 (pp. 447–448) and the transport of §3.8. The registered
source files and their fingerprints are listed in the statement's page.

- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur
  un corps p-adique*, Invent. Math. 139 (2000), 439–455
  (`henniart-2000-simple-proof`).
- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998), 177–210 (`harris-1998-local-langlands`).
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor.
  Nombres Bordeaux 13 (2001), 167–187
  (`henniart-2001-langlands-locale-gln-jtnb`).
