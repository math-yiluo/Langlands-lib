# Reduction of restricted cyclic base change at complex places to six inputs (statement)

Module
`Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityReductionStatement`,
namespace `Langlands.Automorphic.Unramified`. It contains one proposition definition and no
proof: `RestrictedCyclicBaseChangeComplexPlaceCompatibilityReductionStatement.{uF, uE, uV, uW}`.

The proposition is an implication: seven hypotheses (six statements, one of them used over
two fields) imply `RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement.{uF, uE, uV, uW}`
(module `Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement`).
The route goes through gamma factors of twists by Hecke characters, not through a trace
formula, and uses neither the supercuspidal components at the two finite places nor any
property of the isobaric datum beyond unitarity and weak base change.

## The target

`RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement`: let `F` be a CM field and
`E/F` a cyclic extension of prime degree `ℓ`; let `v₀ ≠ v₀^c` be conjugate finite places of
`F`, each with a single place of `E` above it. Let `S` be a cuspidal realization of
`GL_{r+1}` over `F` with unitary central character and supercuspidal components at `v₀` and
`v₀^c`, and `D` unitary isobaric data over `E` that is a weak base change of `S`. Then for
every complex place `v` of `F`, every place `w` of `E` above `v` and every list `ds`, `S` has
the parameter `ds` at `v` if and only if `D` has the parameter
`complexPlaceParameterTransport v w ds` at `w`. This is the compatibility of base change with
the archimedean components in Arthur–Clozel, *Simple algebras, base change, and the advanced
theory of the trace formula*, 1989, Chapter 3, Theorem 5.1 (printed p. 212) and the
definition of strong lifting there, restricted to complex places and to the data above.

## The hypotheses

In the order of the implication:

1. `PairFamilyArchimedeanGammaOrderStatement.{uF, uE, uV, uW, 0, 0}` (module
   `Langlands.Automorphic.Unramified.PairFamilyArchimedeanGammaOrderStatement`): cofinite
   matching of the Euler factors of a family of twisted pairs over `F` with a family of pairs
   over `E` implies equality of the summed orders of their archimedean gamma factors.
2. `IsobaricWeakBaseChangeHeckePairMatchingStatement.{uF, uE, uV, uW, 0, uV, uW}` (module
   `Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeHeckePairMatchingStatement`): the
   pairs `(S ⊗ κ^j, μ)` over `F` and `(Π_i, μ ∘ N_{E/F})` over `E` match cofinitely when
   `⊞ Π_i` is a weak base change of `S` and `κ` has the norm group as kernel.
3. `IsobaricWeakBaseChangeComplexParameterStabilityStatement.{uF, uE, uV, uW}` (module
   `Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeComplexParameterStabilityStatement`):
   the parameters of an isobaric weak base change at the places above a complex place,
   read in the coordinate of that place, agree up to order.
4. `ComplexWeightTwistIsolationStatement.{uF}` (module
   `Langlands.Global.RankinSelberg.ComplexWeightTwistIsolationStatement`): twists of large
   weight at one complex place, and of at least twice that weight at the others, isolate the
   multisets of the `z` and `z̄` exponents at that place.
5. `IsobaricComplexParameterUnlinkedStatement.{uF}` and `.{uE}` (module
   `Langlands.Automorphic.IsobaricComplexParameterUnlinkedStatement`): the parameters of
   unitary isobaric data at complex places contain no linked pair, over `F` and over `E`.
6. `ComplexUnlinkedParameterRecoveryStatement` (module
   `Langlands.Representation.Archimedean.ComplexUnlinkedParameterRecoveryStatement`): an
   unlinked list is determined up to order by its two exponent multisets.

The universe levels: the spectral presentations of the setups are taken in the universes
`uV` over `F` and `uW` over `E` of the weak base change relation of the target; the index
types of the families (`Fin ℓ` and an enumeration of the constituents of `D`) are in `Type`;
the isolation statement is used with the complex places of `F` as index type.

## Why the implication holds

Fix the data of the target, a complex place `v` of `F` and a place `w` above it. `F` is CM,
so `F` and `E` are totally complex and the archimedean factors are products over complex
places.

1. *Parameters.* `S` has a parameter at every complex place, and so has every constituent of
   `D` (`cuspidalArchimedeanParameterExistenceTC`); parameters of a cuspidal realization are
   unique up to order (`CuspidalOperatorRealization.complexPlaceParameters_perm`), and the
   aggregate parameter of `D` at `w` is unique up to order (hypothesis 3 with `w' = w`).
   `complexPlaceParameterTransport v w` is an involution commuting with permutations
   (`complexPlaceParameterTransport_involutive`). So both directions of the equivalence
   follow once one parameter `ds` of `S` at `v` and one parameter `es` of `D` at `w` are shown
   to satisfy `ds ~ complexPlaceParameterTransport v w es`.
2. *Characters.* Let `κ` be a Hecke character of `F` with kernel the norm group
   (`cyclicNormKernelCharacter`); it is trivial at the complex places, which split
   completely. For `N ∈ ℕ`, `cmUnramifiedInfinityRealization` (module
   `Langlands.Global.Arithmetic.CMUnramifiedInfinityProof`) applied to the anticyclotomic
   infinity type with value `±N` at the embeddings of `v` and `±2N` at the embeddings of the
   other complex places gives a Hecke character `μ_N` of `F` whose component at `v` has
   exponent `0` and weight `k = 2mN ≥ N`, and at every other complex place exponent `0` and
   weight `2k`.
3. *Setups.* Build the pair setups `A = (S, RankOneHecke.cuspidal μ_N)` over `F` and
   `U_i = (Π_i, RankOneHecke.cuspidal (μ_N ∘ N_{E/F}))` over `E`, one for each constituent of
   `D` with multiplicity, with contragredients (`cuspidalContragredientExistence`),
   presentations and parameters; over the totally complex fields `F` and `E` they have the
   engine inputs (`exists_engineInputs_tc`). Hypothesis 2 gives the matching of the family
   `(A ⊗ κ^j)_{j < ℓ}` with `(U_i)_i`, and hypothesis 1 gives, for every `s`,
   `ℓ · ord_s γ_∞(A) = Σ_i ord_s γ_∞(U_i)`.
4. *Reading the gamma factors.* The contragredient of a cuspidal realization has the inverse
   parameter (`ComplexPlaceContragredientParameterStatement`, reduced in the Library by
   `complexPlaceContragredientParameterReduction` to the proved premises
   `complexPlaceParameterIrreducible` and `complexStandardPairingParameter`), the rank-one
   realization of `μ_N` has the parameter of `μ_N` (`cuspidal_hasComplexPlaceParameter`),
   and the pair L-factors do not depend on the order of the lists (`complexPairLFactor_perm`).
   So, up to the epsilon factor, `γ_∞(A)` is the product over the complex places `u` of `F` of
   `complexTwistGammaQuotient (ds_u) (μ_{N,u})`, and `γ_∞(U_i)` the product over the complex
   places `w'` of `E` of the same quotients for the parameters of `Π_i` and of
   `(μ_N ∘ N)_{w'}`. Reading everything above `u` in the coordinate of `u` (the quotient is
   unchanged when all characters are conjugated), hypothesis 4 applies with the lists
   `A u = ` `ℓ` copies of `ds_u` and `B u = ` the concatenation over `w' | u` of the
   transported parameters of `D` at `w'`.
5. *Exponents.* Hypothesis 4 gives: the multiset of the `z` exponents of `ℓ` copies of `ds_v`
   equals that of the transported parameters of `D` at the `ℓ` places above `v`
   (`galoisPlacesAboveEquiv`), and the same for the `z̄` exponents. By hypothesis 3 these
   transported parameters are permutations of one list `complexPlaceParameterTransport v w es`,
   and cancelling the factor `ℓ` in the multisets gives the equality of the two exponent
   multisets of `ds_v` and of that list.
6. *Recovery.* `S` is unitarizable (`isUnitarizable_of_hasUnitaryCentralCharacter`), so
   hypothesis 5 over `F`, applied to the singleton of `S`, shows that `ds_v` is unlinked;
   hypothesis 5 over `E` shows that `es` is unlinked, and conjugation of all characters
   preserves unlinkedness (it exchanges the `z` and `z̄` exponents). Hypothesis 6 gives
   `ds_v ~ complexPlaceParameterTransport v w es`.

## Provenance

Derived content, formulated for this Library. Arthur and Clozel prove their Theorem 5.1 of
Chapter 3 (printed pp. 212–213) from the comparison of trace formulas, which separates the
archimedean components with the help of the test functions at infinity. The route here
replaces that comparison, at the complex places, by the comparison of archimedean gamma
factors of twists by Hecke characters, modelled on the comparison of gamma factors by
twists in Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), Lemma 8.13 and §§8.14–8.16 (printed pp. 179–183). The
Hecke characters of prescribed infinity type on a CM field are those of
`cmUnramifiedInfinityRealization`. The recovery of the parameter from the exponents uses the
linked characters of Tadić (*`GL(n, ℂ)^` and `GL(n, ℝ)^`*, Contemporary Mathematics 489,
2009, §3, p. 11).

## Use

The target statement implies the complex-place clauses of the restricted weak base change
statement `RestrictedCyclicWeakBaseChangeComplexPlaceStatement`
(`restrictedCyclicWeakBaseChangeComplexPlaceReduction`, module
`Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeComplexPlaceReductionProof`).
