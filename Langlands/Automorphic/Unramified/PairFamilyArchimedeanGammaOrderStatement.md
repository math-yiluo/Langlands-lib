# The archimedean gamma order of two finite families of cuspidal pairs (statement)

Module `Langlands.Automorphic.Unramified.PairFamilyArchimedeanGammaOrderStatement`, namespace
`Langlands.Global.CuspidalPairFunctionalEquation`. It contains one definition and one
proposition definition, and no proof:

- `CofiniteSphericalPairRankFamilyMatching D η U`, the hypothesis of matching Euler factors,
  for families whose ranks depend on the index;
- `PairFamilyArchimedeanGammaOrderStatement.{uF, uE, uP, uQ, uJ, uI}`.

In words: let `E/F` be an extension of number fields. Let `(π_j, π'_j)`, `j ∈ J`, be finitely
many pairs of cuspidal automorphic representations over `F`, of ranks depending on `j`, let
`η_j` be Hecke characters of `F` trivial at the infinite places, and let `(Π_i, Π'_i)`, `i ∈ I`,
be finitely many pairs of cuspidal automorphic representations over `E`, of ranks depending on
`i`. Assume that at almost all finite places `v` of `F`

`∏_j L_v(z, (π_j ⊗ η_j) × π'_j) = ∏_{w | v} ∏_i L_w(z, Π_i × Π'_i)`,

and the same for the contragredient pairs. Then at every complex number `s`

`Σ_j ord_s γ_∞(z, π_j × π'_j) = Σ_i ord_s γ_∞(z, Π_i × Π'_i)`,

where `γ_∞(z, π × π') = ε_∞(z) L_∞(1 − z, π^∨ × π'^∨) / L_∞(z, π × π')` is the product over
the infinite places of the local gamma factors, as a function of `z`.

Compare `NormTwistedPairGammaOrderStatement`, proved as `normTwistedPairGammaOrder` (module
`Langlands.Automorphic.Unramified.NormTwistedPairGammaOrder`). That theorem compares orders at
one finite place, for a single untwisted pair over `F` and a family over `E` of fixed ranks.
The present statement compares the archimedean block instead, for families on both sides whose
ranks depend on the index, the pairs over `F` twisted by the characters `η j`. The statement is
derived content (see "Provenance").

## Setting and notation from the Library

- `F : Type uF`, `E : Type uE` are number fields with `[Algebra F E]` and compact adele
  quotients; `J : Type uJ` and `I : Type uI` are finite index types; `ψ`, `ψE` are unitary
  additive characters of the adele rings of `F` and `E`.
- `AutomorphicTwistSetup.{uF, uP} ψ r t` (module
  `Langlands.Automorphic.AssociatedGammaAutomorphicFamily`) is the data of a pair of cuspidal
  realizations `T` of `GL_{r+1}` and `T'` of `GL_{t+1}` over `F`, with contragredients `Td`,
  `Td'`, spectral presentations, local additive characters and measures, and archimedean
  parameters `dR`, `dC` (and `dR'`, `dC'`, `dRd`, …) at the real and complex places. Its
  archimedean factors are `infiniteL` (the product over the real and complex places of the
  pair L-factors `realPairLFactor`, `complexPairLFactor` of the parameters of `T` and `T'`),
  `dualInfiniteL` (the same for `Td` and `Td'`) and `infiniteEpsilon` (the product of the
  archimedean pair epsilon factors). They do not depend on a twist
  (`AutomorphicTwistSetup.localFactors_inl`).
- `D.localFactors χ (.inr v)` gives at a finite place `v` the L-factor, dual L-factor and
  epsilon factor of the pair of the local component of `T` twisted by `χ_v` with the local
  component of `T'`.
- `D.HasEngineInputs` (module `Langlands.Global.Factors.CuspidalPairTwistEngineInputs`): for
  every Hecke character `χ` trivial at infinity, the Euler family `D.localFactors χ` has
  partial L-functions outside every sufficiently large finite set of places, with Euler
  products in a right half-plane and the functional equation. Over a totally complex field,
  for a setup of arbitrary ranks whose additive character `ψ` is nontrivial and trivial on
  `F`, the theorem `exists_engineInputs_tc` (module
  `Langlands.Automorphic.AssociatedGammaTCReductionProof`) gives these inputs for each such
  `χ` from the proved completed equation `cuspidalPairGlobalFunctionalEquationTC`.
- `D.SphericalAt v` (module `Langlands.Automorphic.Unramified.WeakInductionGoodPairTwist`):
  the four local components of the setup at `v` are unramified.
- `FinitePlacesAbove E v` and `numberFieldProductFactors` (module
  `Langlands.Global.Factors.NumberFieldEquationGrouping`): the product of local factors over
  the places of `E` above `v` and over the family.
- `meromorphicOrderAt f s` is Mathlib's order of `f` at `s`, in `WithTop ℤ`.

## Definition and statement

`CofiniteSphericalPairRankFamilyMatching D η U`, for `D : (j : J) → AutomorphicTwistSetup ψ (r j) (t j)`,
`η : J → HeckeCharacter F` and `U : (i : I) → AutomorphicTwistSetup ψE (m i) (n i)`: for all but
finitely many finite places `v` of `F`,

1. every `D j` is spherical at `v`;
2. every `U i` is spherical at every place `w` of `E` above `v`;
3. every place `w` above `v` has ramification index `1` over `F`;
4. for every `z : ℂ`, `∏ j, ((D j).localFactors (η j) (.inr v)).lFactor z` equals
   `(numberFieldProductFactors (fun i => (U i).localFactors 1) (.inr v)).lFactor z`, and the
   same with `dualLFactor`.

It extends `CofiniteSphericalPairMatching` of the module
`Langlands.Automorphic.Unramified.NormTwistedPairGammaOrder`, where the lower side is one
untwisted pair and the upper pairs all have the same ranks, to a family of twisted pairs over
`F` and ranks depending on the index on both sides.

`PairFamilyArchimedeanGammaOrderStatement`: for all `F`, `E`, `J`, `I`, `ψ`, `ψE`, rank
functions `r`, `t`, `m`, `n`, and `D`, `η`, `U` as above, if

- every `D j` and every `U i` has the engine inputs,
- every `η j` is trivial at infinity (`HasPrescribedInfinityComponent 1`),
- `CofiniteSphericalPairRankFamilyMatching D η U`,

then for every `s : ℂ`

`∑ j, meromorphicOrderAt (fun z => (D j).infiniteEpsilon z * (D j).dualInfiniteL (1 - z) / (D j).infiniteL z) s`
`= ∑ i, meromorphicOrderAt (fun z => (U i).infiniteEpsilon z * (U i).dualInfiniteL (1 - z) / (U i).infiniteL z) s`.

Remarks on the form.

- The characters `η j` enter only through the matching hypothesis: the archimedean factors of
  a setup do not depend on a twist, and `η j` is trivial at infinity.
- The epsilon factors are exponential functions without zeros, so the orders are those of
  `dualInfiniteL (1 − z) / infiniteL z`; no relation between `ψ` and `ψE` is assumed.
- For empty `J` and `I` both sides are `0`.

## Why the statement is true

The argument is the first half of the two-twist comparison of Henniart and Herb, as the
Library implements it in the proof of `normTwistedPairGammaOrder` (module
`Langlands.Automorphic.Unramified.NormTwistedPairGammaOrder`), applied to the products of the
functional equations of the two families. Fix `s : ℂ`.

1. Let `A` be a finite set of finite places of `F` containing the places where the matching
   fails and the places where some `η j` is ramified. Let `χ` be a Hecke character of `F`
   trivial at infinity. Then every `η j χ` is trivial at infinity, and so is `χ ∘ N_{E/F}`.
2. Outside `A` the local L-factors of the pairs `D j` twisted by `η j χ`, multiplied over `j`,
   equal those of the pairs `U i` twisted by `χ ∘ N_{E/F}`, multiplied over `i` and over the
   places above; the same holds for the dual L-factors. Let `v ∉ A`.
   - If `χ_v` is unramified, then `χ_v = |·|_v^{s_v}` for some `s_v ∈ ℂ`. For every place `w`
     above `v`, `(χ ∘ N)_w = |·|_w^{s_v}`, because the normalized absolute values satisfy
     `|x|_w = |N_{E_w/F_v} x|_v`. The dual factors are those of the contragredient pairs,
     twisted by the inverse characters. So, on both sides, the ordinary factors with the
     additional twist by `χ` (by `χ ∘ N` over `E`) at `z` are the factors of the matching
     hypothesis at `z + s_v`, and the dual factors with the additional twist at `z` are the
     dual factors of the matching hypothesis at `z − s_v`
     (`spherical_factors_of_unramified_twist`, module
     `Langlands.Automorphic.Unramified.WeakInductionGoodPairTwist`, applied to `η j χ` and to
     `η j` over `F` and to `χ ∘ N` over `E`). The matching hypothesis quantifies the
     ordinary and the dual identities separately over all `z`. It therefore applies at
     `z + s_v` for the ordinary factors and at `z − s_v` for the dual factors.
   - If `χ_v` is ramified, then so are all `η_{j,v} χ_v` and, since the places above `v` are
     unramified and the norm maps units onto units, all `(χ ∘ N)_w`. The twisted local
     components are then unramified representations twisted by ramified characters, paired
     with unramified representations, and all these local L-factors and dual L-factors are
     `1` (as in `weakInductionGoodPairTwist`).

   The epsilon factors at finite places are nowhere-vanishing entire functions, so at every
   `v ∉ A` the local gamma factors at `v` of the two sides have the same order at `s`.
3. For each place `p` of `A` there is a depth beyond which every twist by a character `χ` with
   `χ_p` nontrivial on the principal units of that depth makes all local gamma factors at `p`
   and above `p` of order zero: `cuspidalPairRamifiedGammaOrder` for each pair, with
   `η_{j,p} χ_p` of the depth of `χ_p` once that exceeds the conductor of `η_{j,p}`, and
   `weakInductionNormTwistDepth` for the composition with the norm.
4. Choose `χ` trivial at infinity and of large depth at every place of `A`
   (`ramifiedTwistIsolation`). Choose a finite set `B` of finite places of `F` containing `A`,
   the finite exceptional sets given by the engine inputs of the pairs `D j` twisted by
   `η j χ`, and the restrictions to `F` of the finite exceptional sets given by the engine
   inputs of the pairs `U i` twisted by `χ ∘ N`. Let `S = exceptionalPlaces F B`; it contains
   every archimedean place (`archimedeanBlock F ⊆ S`). The products over `j` of the Euler data
   of the twisted pairs `D j` (as in `finiteEulerData_product_holds`), and the grouped
   products over `i` and over the places above of the Euler data of the twisted pairs `U i`
   (`numberFieldEquationGrouping`), are two Euler data over the places of `F`. With item 2
   they satisfy `ComparisonInputs` on `S`, as in the private lemma
   `comparisonInputs_normTwist` of the module of `normTwistedPairGammaOrder`.
   `globalFiniteGammaComparison` (module `Langlands.Global.Factors.FiniteComparisonProof`)
   then gives the equality, as meromorphic functions, of the two finite products over `S` of
   local gamma factors. It does not compare complete products over all places.
5. Take orders at `s`. Each finite product of nonzero meromorphic local gamma factors has as
   order the sum of the orders of its factors, and these orders are finite. By items 2 and 3
   every finite place of `S` contributes the same order on both sides. Cancelling these
   finite contributions, as in the private lemma `retained_order_match` of the module
   `Langlands.Global.Factors.TwoTwistGammaOrderMatching`, leaves the equality of the orders at
   `s` of the two archimedean blocks. On the side of `F` the archimedean block is the product
   over `j` of the archimedean gamma functions of `D j`. On the side of `E` it is the product
   over `i` and over the archimedean places of `E` of those of `U i`. Neither depends on `χ`
   or on `η j` (`AutomorphicTwistSetup.localFactors_inl`). Their orders at `s` are the two
   sums of the statement.

## Provenance

This is derived content, formulated for this Library: the comparison of gamma factors by a
highly ramified twist in Henniart–Herb, *Automorphic induction for `GL(n)` (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), Lemma 8.13 and §§8.14–8.16 (printed
pp. 179–183), which isolates the archimedean and the unramified contributions before the
second twist isolates one finite place. Here the first step is kept and read at infinity, for
finite products of pairs on both sides, with ranks depending on the pair. The family over `F`
twisted by characters `η j` is the form that weak base change gives (Arthur–Clozel, *Simple
algebras, base change, and the advanced theory of the trace formula*, 1989, Chapter 3, proof
of Theorem 3.1, printed p. 201).

## Use

A premise of
`Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityReductionStatement`:
with the Euler matching
`Langlands.Global.CuspidalPairFunctionalEquation.IsobaricWeakBaseChangeHeckePairMatchingStatement`
it compares the archimedean gamma factors of the twists of a cuspidal representation `π` of
`GL_{r+1}(𝔸_F)` by the Hecke characters `μ κ^j` with those of the constituents of an isobaric
weak base change twisted by `μ ∘ N_{E/F}`.
