# Stable descent with the middle-degree occurrence, supercuspidal at the divided place

The module `Langlands.Shimura.PEL.RightFrame.HarrisClozelStableDescentSupercuspidalStatement`
defines one proposition, `ClozelStableDescentOccurrenceSupercuspidalStatement`, in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`. It states it and does not
prove it.

It is the cohomological part of Clozel's transfer for a division algebra with
involution of the second kind, separated from the global Jacquet–Langlands transfer and
from the stability under the involution. Its hypotheses on the automorphic
representation `T` of the division group are the conclusions of
`Langlands.Shimura.HarrisClozel.HarrisClozelSupercuspidalGlobalJLStatement` (module
`Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLStatement`) and of
`Langlands.Shimura.HarrisClozel.HarrisClozelInvolutionStabilityStatement` (module
`Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement`), written out
clause by clause. Its conclusion is the conclusion of
`RightFrame.ClozelMiddleDegreeOccurrenceStatement` (module
`Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement`) for the class
of the cuspidal realization.

## Difference from `ClozelStableDescentOccurrenceStatement`

`ClozelStableDescentOccurrenceSupercuspidalStatement` differs from
`ClozelStableDescentOccurrenceStatement` (module
`Langlands.Shimura.PEL.RightFrame.HarrisClozelStableDescentStatement`) only by the hypothesis
`(P.localComponent w).IsSupercuspidal`, which follows the hypothesis that every local component of
`P` is irreducible and admissible. The other binders, with their order and names, and the conclusion
are those of `ClozelStableDescentOccurrenceStatement`. A proof of
`ClozelStableDescentOccurrenceStatement` therefore proves
`ClozelStableDescentOccurrenceSupercuspidalStatement`, by ignoring the additional hypothesis.

`LocalRealization.IsSupercuspidal` (module `Langlands.Automorphic.SupercuspidalComponent`) asks that
the local realization be irreducible and admissible and that its canonical `p`-adic class lie in the
Jacquet-vanishing supercuspidal class space. Here it is asked of the component of `P` at the place
`w` of `F` above `v₀`, where the algebra is a division algebra and the component of `T` at `w`
corresponds to `P.localComponent w` under the local Jacquet–Langlands transfer
(`IsDivisionLocalTransfer`). Clozel's Proposition 4.11 does not assume it. The Library's
multiplicity one theorem for the Harris–Clozel summand,
`Langlands.Shimura.HarrisClozel.harrisClozelSupercuspidalMultiplicityOne` (module
`Langlands.Shimura.Unitary.HarrisClozelSupercuspidalMultiplicityOneProof`), takes a presentation
supercuspidal at a place where the algebra is divided as a hypothesis.

## Variables

The module uses the variables of
`Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement`, in the same
order: the totally real field `E`, the CM field `F`, quadratic over `E`, the imaginary
quadratic field `L` with `τ₀ : L → ℂ`, the algebra `A` with `Module.Finite ℚ A`, the datum
`D : CentralSimpleUnitaryData E F A (r + 1)` and Harris's charts `C` for the section
`harrisCMSection E (algebraMap L F) τ₀`; the geometric prerequisites of the tower
(`preservation` through `htor`), the representability `q`, the relative dual statements
`existence` and `geometry` and the rigidity `hRigid`. Write `n = r + 1`. The division
group is `G = divisionGroup (E := F) (A := A)`, the group scheme over `F` of units of `A`.

## The statement

`ClozelStableDescentOccurrenceSupercuspidalStatement.{wS, wR} D C preservation … hRigid` says: for
`CompactSpace (AdeleQuotient F)` and an `E`-algebra structure on the adeles of `F` for
which `E → F → 𝔸_F` is a scalar tower (instance arguments; the second pair is used by
the involution `x ↦ σ(x)⁻¹` on `G(𝔸_F)`, `HarrisClozel.divisionAdelicInvolution`),
suppose

1. the hypotheses of `ClozelMiddleDegreeOccurrenceStatement` on the datum: `D` is a
   division algebra; `3 ≤ n` or the totally real field has a real place other than
   `C.distinguished`; `v₀` is a finite place of `E` split in `F`
   (`IsSplitPlace`), the completed algebra is a division algebra at the places of `F`
   above `v₀` (`IsDivisionAbove`), and `D` is quasi-split at every other finite place of
   `E` (`IsQuasiSplitAt`);
2. `S` is a cuspidal realization of `GL_n` over `F`; its class has regular highest weight
   and is conjugate self-dual; `P : CuspidalSpectralPresentation.{0, 0} S` is a
   presentation whose local components are irreducible and admissible at every finite
   place; `w` is a finite place of `F` above `v₀` and `w̄ = Harris.conjPlace F w`; the local
   component `P.localComponent w` is supercuspidal (`LocalRealization.IsSupercuspidal`);
3. `χ` is a character of the idele class group of `F` with `‖χ(z)‖ = 1`, the central
   character of `S.realization`; `b` is a unitary form on `S.realization` that computes
   the band inner product (`OperatorDeterminantSlice.ComputesBandInnerProduct`); these
   define the Hilbert completion `OperatorDeterminantSlice.adelicCompletion S χ hχ hSχ b hb`
   of `S`;
4. `hCST : CentralSplitTorusCharacterStatement.{0}` and `hG : IsConnectedReductive G`
   (the data on which the right regular representation
   `canonicalL2RightAction F G hCST hG` of `G(𝔸_F)` on `L²([G])` for the canonical
   measure is built), and `T` is a closed irreducible subrepresentation of it
   (`IsClosedIrreducible`), such that
   - at every finite place `p` of `F` there is an irreducible admissible representation
     `τ_p` of `G(F_p)` that embeds into the restriction of `T` to `G(F_p)`; at `p = w`
     and `p = w̄` it corresponds to the component `P_p` of `P` under the local
     Jacquet–Langlands transfer (`IsDivisionLocalTransfer`), and at every other `p` it
     is `P_p` in matrix charts (`IsSplitLocalTransfer`);
   - at the archimedean places, `T` contains isometrically a closed irreducible
     subrepresentation of the archimedean part of the completion of `S`, in the matrix
     charts of `A ⊗ 𝔸_{F,∞}` (`IsInfiniteTransfer`);
   - `T` is stable under the involution: isometrically isomorphic to its pullback along
     `x ↦ σ(x)⁻¹` (`IsInvolutionStable D`).

Then there are a number field `K` with an embedding `j : K → ℂ`, a `K`-linear
representation `π_f` of the finite adelic points of the similitude group
`D.rationalInvolution`, an algebraic representation `ρ` of the similitude group over `K`
on a finite-dimensional space, and a small level `U : SmallCMLevel D` such that

- `IsClozelSimilitudeTransfer D C S.isoClass j π_f ρ U`: `π_f` is admissible and
  irreducible over `K̄`; `ρ` is irreducible over `K̄` and of regular highest weight; and
  there are a finite set `S₁` of primes, an algebraic Hecke character `μ` of `F` and a
  spectrum `s` of the class of `S` such that, at every prime `p₀ ∉ S₁` at which `F` is
  unramified, for every unramified chart at `p₀` whose level is the `p₀`-component of
  `U`, every local component `π_{p₀}` of `π_f` (`π_f ≅ π_{p₀} ⊗ π^{p₀}`), every
  `θ : ℂ → ℚ̄_{p₀}` and the place `v_θ = harrisPlace p₀ θ (Φ τ₁)` of `F` outside the
  exceptional set of `s` (`τ₁ = C.distinguished`): `π_{p₀}` is spherical for the chart, a
  right-frame Kottwitz polynomial (`IsKottwitzFramePolynomial`) of `π_{p₀}` exists, and
  for every such polynomial `P ∈ K[X]` and every uniformizer `ϖ` of `F_{v_θ}` the roots
  of `j(P)` are the eigenvalues `tᵢ` of `s` at `v_θ` multiplied by
  `q^{r/2} μ_{v_θ}(ϖ)`, with `q` the residue cardinality of `v_θ`;
- `CMHarrisMiddleDegreeOccurs.{wS, wR} … ρ π_f U`: the Hecke multiplicity space of
  `π_f` in the middle degree `r = n − 1` of the cohomology of the tower with
  coefficients `ρ` at level `U` is nonzero, at every coefficient place above every prime
  `ℓ`, under the fixed-vector comparison in that degree.

The pages of `HarrisClozelSimilitudeTransferStatement` and of its parent-namespace module
`Langlands.Shimura.PEL.HarrisClozelSimilitudeTransferStatement` give the two predicates
of the conclusion in full, with the conventions for the place `v_θ` and the scalar
`μ_{v_θ}(ϖ)`.

## How the statement is obtained

The hypotheses on `T` are what Clozel's global transfer (Clozel 1991, Théorème 3.3(i),
printed p. 108) and its Corollaire 3.4 (printed p. 108) give for the conjugate self-dual
source, in the form of the two Library statements named above. The conclusion is
obtained in Clozel 1991 as follows. Clozel's §5 works with the unitary group
`G₀ = Res_{E/ℚ} U(D, σ)` and the similitude group `GG` (the group of
`D.rationalInvolution`), with `GG / G₀` the multiplier, and with the split scalar centre
`S ≅ 𝔾_m` of `GG` ((5.13)–(5.14), printed p. 136).

- **Stable descent** (Proposition 4.11, printed pp. 129–130). The involution-stable `T`
  descends to an automorphic representation `τ₀` of the unitary group `G₀`, associated
  to `T` by base change at the places outside a finite set and with nonzero
  Euler–Poincaré `(𝔤, K)`-characteristic at the archimedean places; through the split
  matching of `T` with `P`, `τ₀` is unramified-matched with the class of `S`.
- **Passage to the similitude group** (Lemma 5.6, printed pp. 137–138). For a character
  `χ_S` of `S(𝔸_ℚ) ≅ 𝔸_ℚ^×`, trivial on `S(ℚ)`, that agrees with the central character
  of `τ₀` on `S(𝔸_ℚ) ∩ G₀(𝔸_ℚ)`, there is an irreducible admissible representation `τ` of
  `GG(𝔸_ℚ)` occurring in the automorphic forms on `GG` with central character `χ_S` on
  `S(𝔸_ℚ)`, whose restriction to `G₀(𝔸_ℚ)` is a discrete sum of admissible
  representations containing `τ₀`. At the finite places unramified for all the data, the
  exact sequence of `L`-groups (5.17) (printed p. 138) gives a homomorphism from the
  unramified Hecke algebra of `G₀` to that of `GG`, compatible with this restriction; this
  carries the unramified matching of `τ₀` to `τ`.
- **Central normalization in the CM case** (§5.3, printed pp. 142–143). For a CM base
  field, let `P_∞ = ∑_{u | ∞} P_u`, with `P_u` the integer of (5.33) (printed p. 143) at
  the archimedean place `u` of `F`. The character `χ_S` must satisfy
  `χ_{S,∞}(−1) = (−1)^{P_∞}`; Clozel takes `χ_{S,∞} = 1` on the real split scalar torus
  `S(ℝ)` when `P_∞` is even and `χ_{S,∞}(x) = x` when `P_∞` is odd. In the odd case `τ` is
  therefore only essentially unitary, and the multiplicities are those in the automorphic
  forms with the prescribed central character, as in Kottwitz 1992, printed p. 655 and
  the remark on printed p. 658.
- **Cohomological nonvanishing** ((5.18), printed p. 139, and printed p. 143). The
  rational representation `ξ₀` of `G₀` attached to `τ₀` by Proposition 4.11 is extended
  to a representation `ξ` of `GG`, using `GG(ℂ) = S(ℂ) G₀(ℂ)` with `S(ℂ) ≅ ℂ^×`: the scalar
  torus `S(ℂ)` acts trivially when `P_∞` is even and by `z ↦ z⁻¹` when `P_∞` is odd. The
  central character of `ξ` on `S(ℝ)` is then `χ_{S,∞}⁻¹`, so that in the odd case the
  actions of the real scalar torus on `τ_∞` and on the coefficients cancel, and
  `H^*(𝔤, K_∞; τ_∞ ⊗ ξ) ≠ 0`. The coefficient system `ρ` is `ξ` (of regular highest
  weight, as the weight of the class of `S` is regular), and `π_f` is the finite part
  of `τ`, both realized over a number field `K` with `j : K → ℂ`.
- **Unramified comparison** ((5.17), printed p. 138, and (5.24)–(5.31), printed
  pp. 140–141, with the changes of §5.3 for a CM base field, printed pp. 142–144). At a
  prime `p₀` outside a finite set and unramified in `F`, for a chart at `p₀` compatible
  with the level and a local tensor factor `π_{p₀}` of `π_f` at that level, and at a place
  `v_θ` outside the exceptional set of the spectrum of the class of `S`, these give the
  roots of the normalized polynomial of `π_{p₀}` in terms of the Satake parameters of
  the class of `S` at `v_θ`, the factor `q^{r/2}` and an algebraic Hecke character that
  collects the central character of the class of `S` and `χ_S`. Read for the right-frame
  Kottwitz polynomial as on the page of `HarrisClozelSimilitudeTransferStatement`, this
  is the matching clause of `IsClozelSimilitudeTransfer`.
- **Occurrence in the middle degree.** Matsushima's formula,
  `W^i(π_f) ⊗ ℂ ≅ ⊕_{π_∞} m(π_f ⊗ π_∞) H^i(𝔤, K_∞; π_∞ ⊗ ρ)` for Kottwitz's multiplicity
  space `W^i(π_f) = Hom_{𝓗_U}(π_f^U, H^i(S_U(ℂ), ρ))` (Kottwitz 1992, printed p. 655), and
  the concentration of the `(𝔤, K_∞)`-cohomology of regular weight in the middle degree
  `n − 1` (printed p. 658) make `W^{n−1}(π_f) ≠ 0` at a level `U` with `π_f^U ≠ 0`; with
  the comparison between `λ`-adic cohomology and the cohomology of the complex points,
  and the fixed-vector comparison in degree `n − 1`, this is
  `CMHarrisMiddleDegreeOccurs`.

The statement mentions only the division group `G`, through `T`, the similitude group,
through `π_f` and `ρ`, and the tower, through the occurrence. The automorphic spectra of
the unitary group and of the similitude group and the `(𝔤, K)`-cohomology are
intermediate objects of a proof.

## Sources

Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991): Théorème 3.3(i) and Corollaire 3.4
(printed p. 108), Proposition 4.11 (printed pp. 129–130), (5.13)–(5.14) in §5.2
(printed p. 136), Lemma 5.6 (printed pp. 137–138), (5.17)–(5.18) (printed pp. 138–139),
(5.24)–(5.31) (printed pp. 140–141) and §5.3 with (5.32)–(5.33) (printed pp. 142–144). Kottwitz, *On the λ-adic
representations associated to some simple Shimura varieties*, Invent. Math. 108 (1992),
printed pp. 655 and 658. The statement is derived: it is the part of the existence of
Clozel's transfer with the occurrence (`ClozelMiddleDegreeOccurrenceStatement`) that
remains once the global Jacquet–Langlands transfer and the stability under the
involution are supplied.
