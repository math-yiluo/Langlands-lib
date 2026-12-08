# Clozel's automorphic similitude transfer, supercuspidal at the divided place

The module `Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicTransferSupercuspidalStatement`
defines one proposition, `ClozelAutomorphicSimilitudeTransferSupercuspidalStatement`, in the
namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`. It states it and does not prove
it.

It is the automorphic part of `ClozelStableDescentOccurrenceSupercuspidalStatement` (module
`Langlands.Shimura.PEL.RightFrame.HarrisClozelStableDescentSupercuspidalStatement`): the same
hypotheses, except those concerning the Shimura tower, and in the conclusion, in place of the
occurrence
`CMHarrisMiddleDegreeOccurs` in the cohomology of the tower, a nonzero vector of `π_f` fixed
at the level of `U` and the embedding and cohomology condition
`IsCohomologicalAutomorphicFinitePart` in degree `r` (module
`Langlands.Shimura.Unitary.SimilitudeCohomologicalForms`). With the admissibility and absolute
irreducibility of `π_f` from the transfer clause, these say that `π_f` belongs to an
automorphic representation of the similitude group with nonzero `(𝔤, K_∞)`-cohomology in
degree `r`. The passage from this conclusion to the occurrence is
`CMHarrisMatsushimaOccurrenceStatement` (module
`Langlands.Shimura.PEL.HarrisCMMatsushimaOccurrenceStatement`), and the module
`Langlands.Shimura.PEL.RightFrame.HarrisClozelStableDescentReduction` proves that
`ClozelAutomorphicSimilitudeTransferStatement` and `CMHarrisMatsushimaOccurrenceStatement`
together imply `ClozelStableDescentOccurrenceStatement`. This file does not contain the
corresponding implication for the statements with the hypothesis at `w`.

## Difference from `ClozelAutomorphicSimilitudeTransferStatement`

`ClozelAutomorphicSimilitudeTransferSupercuspidalStatement` differs from
`ClozelAutomorphicSimilitudeTransferStatement` (module
`Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicTransferStatement`) only by the hypothesis
`(P.localComponent w).IsSupercuspidal`, which follows the hypothesis that every local component of
`P` is irreducible and admissible. The other binders, with their order and names, and the conclusion
are those of `ClozelAutomorphicSimilitudeTransferStatement`. A proof of
`ClozelAutomorphicSimilitudeTransferStatement` therefore proves
`ClozelAutomorphicSimilitudeTransferSupercuspidalStatement`, by ignoring the additional hypothesis.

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
`Langlands.Shimura.PEL.RightFrame.HarrisClozelStableDescentStatement` that do not concern the
tower, in the same order: the totally real field `E`, the CM field `F`, quadratic over `E`,
the imaginary quadratic field `L` with `τ₀ : L → ℂ`, the algebra `A` with `Module.Finite ℚ A`,
the datum `D : CentralSimpleUnitaryData E F A (r + 1)` and Harris's charts `C` for the section
`harrisCMSection E (algebraMap L F) τ₀`. Write `n = r + 1`. The division group is
`G = divisionGroup (E := F) (A := A)`, the group scheme over `F` of units of `A`, and `GG` is
the similitude group of `D.rationalInvolution`. The module declares, as the target module does,
local `AddCommGroup` instances on the spaces of automorphic functions of `GL_m` over `F` that
are submodules, so that the hypotheses elaborate as in the target.

## The statement

`ClozelAutomorphicSimilitudeTransferSupercuspidalStatement D C` says: for
`CompactSpace (AdeleQuotient F)` and an `E`-algebra structure on the adeles of `F` for which
`E → F → 𝔸_F` is a scalar tower
(instance arguments; the second pair is used by the involution `x ↦ σ(x)⁻¹` on `G(𝔸_F)`),
suppose

1. `D` is a division algebra; `3 ≤ n` or the totally real field has a real place other than
   `C.distinguished`; `v₀` is a finite place of `E` split in `F` (`IsSplitPlace`), the completed
   algebra is a division algebra at the places of `F` above `v₀` (`IsDivisionAbove`), and `D`
   is quasi-split at every other finite place of `E` (`IsQuasiSplitAt`);
2. `S` is a cuspidal realization of `GL_n` over `F`; its class has regular highest weight and is
   conjugate self-dual; `P : CuspidalSpectralPresentation.{0, 0} S` is a presentation whose
   local components are irreducible and admissible at every finite place; `w` is a finite
   place of `F` above `v₀` and `w̄ = Harris.conjPlace F w`; the local component
   `P.localComponent w` is supercuspidal (`LocalRealization.IsSupercuspidal`);
3. `χ` is a character of the idele class group of `F` with `‖χ(z)‖ = 1`, the central character
   of `S.realization`; `b` is a unitary form on `S.realization` that computes the band inner
   product (`OperatorDeterminantSlice.ComputesBandInnerProduct`); these define the Hilbert
   completion `OperatorDeterminantSlice.adelicCompletion S χ hχ hSχ b hb` of `S`;
4. `hCST : CentralSplitTorusCharacterStatement.{0}` and `hG : IsConnectedReductive G` (the data
   on which the right regular representation `canonicalL2RightAction F G hCST hG` of `G(𝔸_F)`
   on `L²([G])` for the canonical measure is built), and `T` is a closed irreducible
   subrepresentation of it (`IsClosedIrreducible`), such that
   - at every finite place `p` of `F` there is an irreducible admissible representation `τ_p`
     of `G(F_p)` that embeds into the restriction of `T` to `G(F_p)`; at `p = w` and `p = w̄` it
     corresponds to the component `P_p` of `P` under the local Jacquet–Langlands transfer
     (`IsDivisionLocalTransfer`), and at every other `p` it is `P_p` in matrix charts
     (`IsSplitLocalTransfer`);
   - at the archimedean places, `T` contains isometrically a closed irreducible
     subrepresentation of the archimedean part of the completion of `S`, in the matrix charts
     of `A ⊗ 𝔸_{F,∞}` (`IsInfiniteTransfer`);
   - `T` is stable under the involution: isometrically isomorphic to its pullback along
     `x ↦ σ(x)⁻¹` (`IsInvolutionStable D`).

These are exactly the hypotheses of `ClozelStableDescentOccurrenceSupercuspidalStatement`, in the
same order
and with the same binder names, without the tower parameters `preservation … hRigid`. The
hypotheses on `T` are the conclusions of the Library statements
`Langlands.Shimura.HarrisClozel.HarrisClozelSupercuspidalGlobalJLStatement` and
`Langlands.Shimura.HarrisClozel.HarrisClozelInvolutionStabilityStatement`.

Then there are a number field `K` with an embedding `j : K → ℂ`, a `K`-linear representation
`π_f` of `GG(𝔸_f) = D.rationalInvolution.FiniteAdelicPoints` on `V`, an algebraic
representation `ρ` of the similitude group over `K` on a finite-dimensional `W`, and a small
level `U : SmallCMLevel D` such that

- `RightFrame.IsClozelSimilitudeTransfer D C S.isoClass j π_f ρ U` (module
  `Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement`): `π_f` is
  admissible and irreducible over `K̄`; `ρ` is irreducible over `K̄` and of regular highest
  weight; and the unramified matching of `π_f` with the class of `S` holds at the good primes,
  in the right-frame normalization. There are a finite set `S₁` of primes, an algebraic Hecke
  character `μ` of `F` and a spectrum `s` of the class of `S` such that, at every prime
  `p₀ ∉ S₁` at which `F` is unramified, for every unramified chart at `p₀` whose level is the
  `p₀`-component of the ordinary level `(inverseOpposite U.obj).subgroup` (a level-compatible
  chart), every local component `π_{p₀}` of `π_f` (`π_f ≅ π_{p₀} ⊗ π^{p₀}`) and every place
  `w = v_θ` of `F` above `p₀` outside the exceptional set of `s`, three things hold. First,
  `π_{p₀}` is spherical for the chart. Second, a right-frame Kottwitz polynomial
  `P ∈ K[X]` of `π_{p₀}` exists (`IsKottwitzFramePolynomial`). Third, every such `P` has, through
  `j`, the roots `q_w^{(n−1)/2} μ_w(ϖ_w) tᵢ`, with `tᵢ` the eigenvalues of `s` at `w`, for every
  uniformizer `ϖ_w`. `IsKottwitzFramePolynomial` is Kottwitz's polynomial for the ordinary
  Hecke component `π_{p₀}`: the inverse-opposite identification of the right frame group with
  the ordinary similitude group negates the cocharacter, and the polynomial is that of the dual
  of the pinned Kottwitz representation (module `Langlands.Shimura.Unitary.KottwitzFramePolynomial`).
  The predicate of the same name in the parent namespace (module
  `Langlands.Shimura.PEL.HarrisClozelSimilitudeTransferStatement`) uses `IsKottwitzPolynomial`
  of the original cocharacter instead, and is not the one used here;
- some nonzero `v ∈ V` is fixed by `π_f(g)` for every `g` in `(inverseOpposite U.obj).subgroup`,
  the ordinary compact open subgroup `{g | op g⁻¹ ∈ U}` of `GG(𝔸_f)` attached to `U`, which is
  the level of the Hecke multiplicity space `cmHarrisLambdaTowerHeckeMultiplicity` at `U`;
- `IsCohomologicalAutomorphicFinitePart D C j π_f ρ r`, the embedding and cohomology
  condition: there are an irreducible `(𝔤, K_∞)`-module `π_∞` and an injective map
  `π_∞ ⊗_ℂ (ℂ ⊗_{K,j} V) → 𝒜(GG)` into the automorphic forms on `GG`, equivariant for `𝔤_ℂ`,
  `K_∞` and `GG(𝔸_f)`, such that `H^r(𝔤, K_∞; π_∞ ⊗ ξ) ≠ 0` for the coefficient system
  `ξ = ℂ ⊗_{K,j} W` of `ρ`. Together with the admissibility and absolute irreducibility of the
  first clause and the nonzero vector of the second, it says that `π_f` is the finite part of
  an automorphic representation of `GG` with nonzero cohomology in degree `r`.

## How the statement is obtained

The route is that of Clozel 1991 summarized on the page of
`ClozelStableDescentOccurrenceStatement`, without its last step (the occurrence in the
cohomology of the tower). Clozel's §5 works with the unitary group `G₀ = Res_{E/ℚ} U(D, σ)`, the
similitude group `GG` and the split scalar centre `S ≅ 𝔾_m` of `GG` ((5.13)–(5.14), printed
p. 136).

- **Stable descent** (Proposition 4.11, printed pp. 129–130). The involution-stable `T`
  descends to an automorphic representation `τ₀` of `G₀`, associated to `T` by base change
  outside a finite set of places and with nonzero Euler–Poincaré `(𝔤, K)`-characteristic at the
  archimedean places; through the split matching of `T` with `P`, `τ₀` is unramified-matched
  with the class of `S`.
- **Passage to the similitude group** (Lemma 5.6, printed pp. 137–138). There is an irreducible
  admissible representation `τ` of `GG(𝔸_ℚ)` occurring in the automorphic forms on `GG` with a
  central character `χ_S` on `S(𝔸_ℚ)`, whose restriction to `G₀(𝔸_ℚ)` contains `τ₀`; the exact
  sequence of `L`-groups (5.17) (printed p. 138) carries the unramified matching of `τ₀` to `τ`.
  For a CM base field, §5.3 (printed pp. 142–143) fixes `χ_{S,∞}` by the parity `P_∞` of
  (5.33).
- **Cohomological nonvanishing** ((5.18), printed p. 139, and printed p. 143). The rational
  representation `ξ₀` of `G₀` attached to `τ₀` extends to a representation `ξ` of `GG` with
  `H^*(𝔤, K_∞; τ_∞ ⊗ ξ) ≠ 0`. As `ξ` has regular highest weight, this cohomology is concentrated
  in the middle degree `n − 1 = r` for the essentially unitary `τ_∞` (Kottwitz 1992, printed
  p. 658, by Vogan–Zuckerman 1984, Theorems 5.5 and 5.6, printed pp. 74–75; essential
  unitarity is the next step), so `H^r(𝔤, K_∞; τ_∞ ⊗ ξ) ≠ 0`.
- **Essential unitarity.** As `D` is a division algebra, `GG(ℚ)\GG(𝔸)` is compact modulo the
  split centre `A_G(ℝ)° = ℝ_{>0}`. After a twist by a character of the multiplier, `τ` occurs
  in `L²(GG(ℚ) A_G(ℝ)°\GG(𝔸))`, so `τ_∞` is essentially unitary. This is the hypothesis under
  which Kottwitz (1992, printed p. 658) applies Vogan–Zuckerman in the previous step.
- **Rationality** (Clozel, printed p. 134, (5.5)–(5.6)). If an automorphic representation `τ`
  satisfies `H^i(𝔤, K_∞; τ_∞ ⊗ ξ_ℂ) ≠ 0` for an irreducible rational representation `ξ_ℂ`
  (5.5), Clozel notes that `τ_f = ⊗_{p ≠ ∞} τ_p` is defined over a number field (citing [11,
  Prop. 3.16] there). He chooses a number field `K ⊂ ℂ` over which `τ_f` and `ξ_ℂ` are
  defined, with `ξ_ℂ = ξ ⊗_K ℂ`, and forms the multiplicity space
  `W^i(τ_f) = Hom_{𝓗_K}(τ_f^K, H^i(S_K(ℂ), 𝓛))` (5.6) for the local system `𝓛` of `ξ`. Here `ρ`
  is this model `ξ` of the coefficient system, `π_f : Representation K GG(𝔸_f) V` is a model
  of `τ_f` (so `ℂ ⊗_{K,j} V ≅ τ_f`), and `j` is the inclusion `K ⊂ ℂ`. As `ξ_ℂ` and `τ_f` are
  irreducible, `ρ` and `π_f` are irreducible over `K̄`, and `π_f` is admissible because `τ_f`
  is.
- **The embedding.** Let `π_∞ = τ_∞^{(K_∞)}` be the space of `K_∞`-finite vectors of `τ_∞`
  (its Harish-Chandra module), an irreducible `(𝔤, K_∞)`-module. The vectors of the closed
  irreducible subspace `τ ⊂ L²` that are `K_∞`-finite and fixed by an open subgroup of
  `GG(𝔸_f)` are smooth (as `τ` is admissible) and `Z(𝔤_ℂ)`-finite (`Z(𝔤_ℂ)` acts on them by
  scalars), hence
  automorphic forms on `GG` after undoing the twist (Borel–Jacquet 1979, 4.6, printed
  pp. 196–197; a `K_∞`-finite vector of `τ` without finite level need not be one). They form
  `τ_∞^{(K_∞)} ⊗ τ_f` with `τ_f` the smooth vectors of the finite part, and the occurrence of
  `τ` gives the map
  `Ψ : π_∞ ⊗_ℂ (ℂ ⊗_{K,j} V) ≅ τ_∞^{(K_∞)} ⊗ τ_f → 𝒜(GG)`, `φ_∞ ⊗ φ_f ↦` the automorphic form
  of `τ` corresponding to `φ_∞ ⊗ φ_f`. It intertwines `π_∞(k) ⊗ 1` and `π_∞(x) ⊗ 1` with right
  translation and its derivative, and `1 ⊗ τ_f(h)` with right translation by `h ∈ GG(𝔸_f)`. It
  is injective because `τ_∞^{(K_∞)} ⊗ τ_f` is irreducible.
- **The level.** As `τ_f` is smooth, every nonzero vector is fixed by an open compact subgroup;
  shrinking it gives a small level `U` at which `π_f` has a nonzero fixed vector.
- **Unramified comparison** ((5.17), printed p. 138, and (5.24)–(5.31), printed pp. 140–141,
  with the changes of §5.3, printed pp. 142–144). This is the matching clause of
  `RightFrame.IsClozelSimilitudeTransfer`, in the normalization of `IsKottwitzFramePolynomial`
  for the ordinary component `π_{p₀}` at a level-compatible chart, as on the page of
  `Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement`.

The conclusion asks for one triple `(π_f, ρ, U)` with all three properties: the same `U`
enters the matching clause of `IsClozelSimilitudeTransfer` (through the `p₀`-components of its
level) and the fixed-vector clause, and the same `π_f` and `ρ` enter the cohomological clause.

## Sources

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de
GL(n)*, Publ. Math. IHÉS 73 (1991): Proposition 4.11 (printed pp. 129–130), (5.13)–(5.14)
(printed p. 136), (5.5)–(5.6) (printed p. 134), Lemma 5.6 (printed pp. 137–138), (5.17)–(5.18) (printed pp. 138–139),
(5.24)–(5.31) (printed pp. 140–141) and §5.3 with (5.32)–(5.33) (printed pp. 142–144).
Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*, Invent.
Math. 108 (1992), printed p. 655 (with Kottwitz's hypotheses: a number field, a coefficient
system irreducible over its algebraic closure and an admissible finite part irreducible over
it) and printed p. 658 (concentration in the middle degree for essentially unitary `π_∞` and
regular highest weight). Vogan–Zuckerman, *Unitary representations with
non-zero cohomology*, Compositio Math. 53 (1984), Theorems 5.5 and 5.6 (printed pp. 74–75).
Borel–Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure Math. 33,
part 1 (1979), 4.6 (printed pp. 196–197: the closed irreducible invariant subspaces of the
cuspidal `L²` with a given central character, whose admissible vectors are the cusp forms).
The statement is derived: it is the part of
`ClozelStableDescentOccurrenceSupercuspidalStatement` that does not involve the cohomology of the
Shimura tower.
