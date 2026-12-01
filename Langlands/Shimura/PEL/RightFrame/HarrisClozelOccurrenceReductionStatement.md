# Reduction of Clozel's transfer with the middle-degree occurrence

The module `Langlands.Shimura.PEL.RightFrame.HarrisClozelOccurrenceReductionStatement`
defines one proposition, `ClozelMiddleDegreeOccurrenceReductionStatement`, in the
namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`. It states it and
does not prove it.

The proposition is an implication between statements already in the Library. Its
conclusion is `RightFrame.ClozelMiddleDegreeOccurrenceStatement` (module
`Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement`): Clozel's
transfer to the similitude group, chosen so that its finite part occurs in the middle
degree of the cohomology of the tower. Its hypotheses split that statement into the global
Jacquet–Langlands transfer, the stability of its output under the involution, global
facts on the conjugate self-dual cuspidal class, local facts on the division datum, and
the cohomological remainder `ClozelStableDescentOccurrenceStatement` (module
`Langlands.Shimura.PEL.RightFrame.HarrisClozelStableDescentStatement`).

## Variables

The module uses the variables of
`Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement`, in the same
order: the totally real field `E`, the CM field `F`, quadratic over `E`, the imaginary
quadratic field `L` with `τ₀ : L → ℂ`, the algebra `A` with `Module.Finite ℚ A`, the datum
`D : CentralSimpleUnitaryData E F A (r + 1)` and Harris's charts `C` for the section
`harrisCMSection E (algebraMap L F) τ₀`; the geometric prerequisites of the tower
(`preservation` through `htor`), the representability `q`, the relative dual statements
`existence` and `geometry` and the rigidity `hRigid`. Write `n = r + 1`. The universe
parameters `wS, wR` are those of the derived categories in `CMHarrisMiddleDegreeOccurs`.

## The statement

`ClozelMiddleDegreeOccurrenceReductionStatement.{wS, wR} D C preservation … hRigid` says
that the following seven propositions together imply
`ClozelMiddleDegreeOccurrenceStatement.{wS, wR} D C preservation … hRigid`:

1. `HarrisClozel.HarrisClozelSupercuspidalGlobalJLStatement` (module
   `Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLStatement`): the global
   Jacquet–Langlands transfer of a cuspidal realization of `GL_n` over a CM field, trivial
   on the split centre, with square-integrable and supercuspidal components at two
   conjugate division places, to a closed irreducible summand `T` of the `L²` of the
   division group;
2. `HarrisClozel.HarrisClozelInvolutionStabilityStatement` (module
   `Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement`): such a summand
   whose finite constituents match the source at almost every place in matrix charts is
   isometrically stable under `x ↦ σ(x)⁻¹`;
3. `Harris.ConjugateSelfDualSquareIntegrablePairStatement.{0, 0}` (module
   `Langlands.Global.Arithmetic.HarrisConjugateSquareIntegrablePairStatement`): a
   conjugate self-dual cuspidal class with a supercuspidal component at `w` has a
   representative `S` and a presentation `P` with irreducible admissible components at
   every finite place, supercuspidal and square-integrable at `w` and at its conjugate
   `w̄ = Harris.conjPlace F w`;
4. `Harris.ConjugateSelfDualSplitCentreStatement.{0}` (same module): a conjugate
   self-dual cuspidal realization is trivial on the split centre;
5. `FiniteUnitary.SplitPlaceConjugatePairStatement.{0, 0}` (module
   `Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatumStatement`): above a place `v₀` of the
   totally real field split in the CM field, a place `w` differs from its conjugate, the
   conjugate lies above `v₀`, and these two are the only places above `v₀`;
6. `FiniteUnitary.QuasiSplitIsSplitAtStatement.{0, 0, 0}` (same module): where the
   datum is quasi-split, the completed algebra is a matrix algebra at every place above;
7. `ClozelStableDescentOccurrenceStatement.{wS, wR} D C preservation … hRigid`: for the
   datum `D` and every summand `T` with the conclusions of items 1 and 2 for a realization
   `S` of a conjugate self-dual class of regular highest weight, there are a transfer
   output `IsClozelSimilitudeTransfer D C S.isoClass j π_f ρ U` and the occurrence
   `CMHarrisMiddleDegreeOccurs … ρ π_f U` for the same coefficient system `ρ`, finite
   part `π_f` and small level `U`. The occurrence predicate (module
   `Langlands.Shimura.PEL.HarrisClozelSimilitudeTransferStatement`) says: for every prime
   `ℓ`, every choice of the derived-category instances and every coefficient place `λ` of
   `K` above `ℓ`, under the fixed-vector comparison in degree `r = n − 1`, the Hecke
   multiplicity space `cmHarrisLambdaTowerHeckeMultiplicity` of `π_f ⊗_K K_λ` in degree
   `r` at `U` is nonzero.

Items 1 to 6 are stated for all fields and algebras in the given universes; item 7 and
the conclusion are about the fixed datum `D`, the charts `C` and the tower.

## Intended proof

Fix the hypotheses of `ClozelMiddleDegreeOccurrenceStatement`: `𝔸_F/F` compact, `D` a
division algebra, `3 ≤ n` or a second real place, a place `v₀` of `E` split in `F` with
`A` divided at the places above it (`IsDivisionAbove`) and `D` quasi-split at the other
finite places of `E`, and a conjugate self-dual class `c` of regular highest weight with a
supercuspidal component (`HasSupercuspidalComponent.{0, 0}`) at a place `w` above `v₀`.

1. Item 3 gives `S` with `S.isoClass = c` and `P` with the local properties at every
   place, at `w` and at `w̄`. Item 4 gives the triviality of `S` on the split centre.
2. The Library theorem `conjugateSelfDualUnitaryCentralCharacter` gives a unitary central
   character `χ` of `S.realization`. The unitary form `b` is
   `OperatorDeterminantSlice.unitaryForm`, whose square-integrability input on the band is
   the Library lemma `memLp_cuspidal_toQuotient_band`; `unitaryForm_inner` says that it
   computes the band inner product. The input `hCST` is the Library theorem
   `centralSplitTorusCharacter`, and `hG` is the connectedness and reductivity of the unit
   group of the central simple algebra `A` (`FiniteAlgebraUnits.isConnectedReductive`).
   The `E`-algebra structure on `𝔸_F` is the one through `F`
   (`Algebra.compHom`), for which `E → F → 𝔸_F` is a scalar tower; items 2 and 7 take it as
   instance arguments.
3. Item 5 at `v₀` and `w` gives `w ≠ w̄`, `w̄` above `v₀`, and that every place above `v₀`
   is `w` or `w̄`. So `A` is divided at `w` and at `w̄`. A finite place `p` of `F` other
   than `w` and `w̄` lies above a place of `E` other than `v₀`, where `D` is quasi-split, so
   item 6 makes the completed algebra a matrix algebra at `p`. These are the hypotheses of
   item 1 at the pair `w`, `w̄`, which gives `T`.
4. Outside the finite set `{w, w̄}`, item 1 gives at every finite place an irreducible
   admissible constituent of `T` (`IsFiniteConstituent`) matching the component of `P` in
   a matrix chart (`IsSplitLocalTransfer`). This is the hypothesis of item 2 with the bad
   set `{w, w̄}`, so `T` is stable under the involution.
5. Item 7, applied to `S`, `P`, `w`, `χ`, `b`, `T` and the conclusions of steps 3 and 4,
   gives the transfer output and the occurrence for `S.isoClass = c`.

## Sources

This is the order of the argument in L. Clozel, *Représentations galoisiennes associées
aux représentations automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991):
the global transfer to the division algebra, Théorème 3.3(i), and its stability under the
involution, Corollaire 3.4 (§3.1, printed p. 108); the descent to the unitary group,
Proposition 4.11 (printed pp. 129–130); the passage to the similitude group and the
cohomological argument in the proof of Théorème 5.3 (§5.2, printed pp. 133–142); and the
CM case, §5.3 (printed pp. 142–144). The local hypothesis of Théorème 5.7(ii) (printed
p. 142) is a discrete-series component at the places above one place `v₀` of the totally
real field split in the CM field, with a second such place `v₁ ≠ v₀` required when
`n ≡ 2 (mod 4)` and the degree of the totally real field over `ℚ` is odd. This reduction
uses instead the one-place division profile of the Library's datum (one split place `v₀`,
the algebra divided at the two places above it and quasi-split elsewhere), which is
case (ii) of Proposition 2.3 (printed pp. 105–106) and is available for every `n` when the
totally real field has even degree, and the stronger supercuspidal hypothesis of the Library's
Jacquet–Langlands and square-integrable pair statements. The reduction is derived: it
records which of the Library's statements supply each step.
