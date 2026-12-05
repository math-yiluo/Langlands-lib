# Fourier coset vanishing for the descended character of an open subgroup

The module `Langlands.BaseChange.SubgroupCharacter.SubgroupDescendedFourierVanishing` proves the
large-frequency Fourier vanishing step of the semisimple descent for an open subgroup `K` of the
unit group of a finite-dimensional semisimple ultrametric normed algebra `A`. The Library proves
this step as `cyclicDescendedFourierVanishing` for the semidirect product of `GL_n(E)` with a
cyclic group. The intended case here is `A = M_n(F)` and `K = det⁻¹(N)` for an open subgroup `N`
of finite index in `Fˣ`. Two things change. The group is `K` itself, and the localization input
is `subgroupCompactTraceLocalization` from the module
`Langlands.BaseChange.SubgroupCharacter.SubgroupCompactTraceLocalization`. The additive
distribution on the centralizer only needs to be invariant under an open subgroup `Γ` of its
unit group, not under all of it: for `K = det⁻¹(N)` the natural invariance group is the group of
units of the centralizer that lie in `K`.

Notation: `S = adjointFixedAlgebra α` is the subalgebra of fixed points of an algebra
automorphism `α` of `A`, `U = adjointConjugationDomain α` is the Library's descent domain in
`S`, and `U_K = subgroupConjugationDomain α K` is the part of `U` on which `1 + y` lies in `K`.
`subgroupSliceConjugation α K s : K × U_K → K` is the descent map `(g, y) ↦ g (s (1 + y)) g⁻¹`
of the module `Langlands.BaseChange.SubgroupCharacter.SubgroupSemisimpleDescent`. `L(X, r)` is
the closed ball of radius `r` about `0` in `X`, as an additive subgroup, and
`normUnitCongruence r ≤ Xˣ` is `{k : ‖k - 1‖ ≤ r}`. `subgroupNormSlice α K ht ht₁ htK htU` is the
chart `m ↦ m - 1` from `normUnitCongruence t` of `S` to `U_K` of the module
`Langlands.BaseChange.SubgroupCharacter.SubgroupCompactDescent`, and
`isOpenEmbedding_subgroupNormSlice` states that it is an open embedding when `K` is open.
`IsSubgroupConjugationInvariant Γ D` (module
`Langlands.HarmonicAnalysis.UnitConjugation.SubgroupInvariantDistribution`) means that `D` is
invariant under conjugation by every element of `Γ`.

## Evaluation of an orbit under subgroup invariance

The Library's `orbitFourierEvaluation` and `exponentialTraceFourier` assume a distribution
invariant under conjugation by all units, although their proofs use only the elements of the
subgroup `B` that moves the orbit. The module restates them under invariance by `B`, with the
same proofs.

- `latticeCharacterTest_add_mem_annihilator he L hLo hLc z a ha`: for a self-dual bicharacter `e`
  of a normed ring `R` and a compact open additive subgroup `L`, the lattice character test
  `latticeCharacterTest he L hLo hLc z` (the function `x ↦ e(x, z)` on `L`, extended by zero)
  is unchanged when `a` in the annihilator of `L` is added to `z`.
- `latticeCharacterTest_conjugation_of_mem he L hLo hLc B hBL hBe k hk z`: if every element of a
  subgroup `B ≤ Rˣ` maps `L` into `L` (`hBL`) and preserves `e` under simultaneous conjugation
  (`hBe`), then for `k ∈ B` the test centred at `k z k⁻¹` is the pullback of the test centred at
  `z` along conjugation by `k⁻¹`.
- `subgroupOrbitFourierEvaluation he L hLo hLc μ B J a z c T χ hBL hBe hInv hz hχ`: let `R` be
  moreover locally compact, second countable, with a compact open exhaustion and Borel
  σ-algebra, `μ` an additive Haar measure, `A` the annihilator of `L` and `f` the indicator test
  of the coset `a + A` (`latticeCosetTest`). If `T` is a distribution on `R` invariant under
  conjugation by `B`, the points `z i`, `i ∈ J`, lie in `conjugationCosetOrbit B A a` (the points
  `u a u⁻¹ + l`, `u ∈ B`, `l ∈ A`), and `χ = c • ∑_{i ∈ J} latticeCharacterTest (z i)`, then
  `μ(A) · T χ = (c · |J|) · T (f̂)`, where `f̂ = bicharacterFourierSB μ he f`; if moreover
  `c ≠ 0` and `J` is nonempty, then `T χ = 0` if and only if `T f̂ = 0`.
- `subgroupExponentialTraceFourier he μ hr hr₁ E hj D T B Z O τ hτ hE hAgree hInv hBL hBe hO
  hOne hTrace`: for `R` (here called `A`) a proper ultrametric normed ring, second countable,
  with a compact open exhaustion and Borel σ-algebra, `0 < r < 1`, a homeomorphism `E` from the
  closed ball of radius `r` onto `normUnitCongruence r` with `E x = exp x` (`hE`), an open
  embedding `j` of `normUnitCongruence r` into a Hausdorff space `Y`, a distribution `D` on `A`
  invariant under conjugation by `B` (`hInv`), a distribution `T` on `Y` with
  `ExponentialTraceChartAgreement` of `D` and `T` along `E` and `j` (`hAgree`), `B` preserving
  `L(A, r)` and `e` (`hBL`, `hBe`), a nonempty finite set `O` of characters of `L(A, r)` equal
  to `latticeCharacterOrbit he L(A, r) B Z` (`hO`, `hOne`), and a smooth finite-dimensional
  representation `τ` of `normUnitCongruence r` whose character at `exp x` is `∑_{χ ∈ O} χ(x)`
  (`hTrace`): `T` vanishes on the extension along `j` of the compact trace test of `τ` if and
  only if `D` vanishes on the Fourier transform of the indicator of the coset of the annihilator
  of `L(A, r)` centred at `Z`. This is the Library's `ExponentialTraceFourierStatement` with
  `IsSubgroupConjugationInvariant B D` in place of `IsConjugationInvariant D`.

## Exponential chart agreement

`SubgroupExponentialTestAgreement α K hK Dexp T` has as parameters a proper nontrivially normed
field `F`; a normed `F`-algebra `A` with ultrametric norm, complete and finite-dimensional; an
`F`-algebra automorphism `α` of `A`; a subgroup `K` of `Aˣ` with a proof `hK` that `K` is open;
a distribution `Dexp` on `S`; and a distribution `T` on `U_K`. It states: there is `δ > 0` such
that for every `0 < t ≤ δ` with `t < 1`, `normUnitCongruence t ⊆ K` in `Aˣ` and the closed ball
of radius `t` of `S` contained in `U`, and every homeomorphism `E` from the closed ball of radius
`t` of `S` onto `normUnitCongruence t` of `Sˣ` with `E x = exp x`, the Library's
`ExponentialTraceChartAgreement` holds for `Dexp` and `T` along `E` and `subgroupNormSlice`: `Dexp`
and `T` agree on the tests of `normUnitCongruence t`, transported to the ball by `E⁻¹` and to
`U_K` by `subgroupNormSlice`.

## The statement

`SubgroupDescendedFourierVanishingStatement α K s ν ρ π hπ ψ P T Γ Dexp` has as parameters a
proper nontrivially normed field `F` with ultrametric norm and characteristic zero; a normed
`F`-algebra `A` with ultrametric norm, complete, finite-dimensional, second countable, with a
compact open exhaustion and Borel σ-algebras on `A` and `Aˣ`; an `F`-algebra automorphism `α` of
`A`; a subgroup `K` of `Aˣ` that is locally compact and totally disconnected, with `s ∈ K`;
Borel σ-algebras on `S` and `Sˣ`; a right-invariant Haar measure `ν` on `K`; an additive Haar
measure `ρ` on `S`; an admissible representation `π` of `K` on a complex vector space `W`
(witness `hπ`), with character distribution `D = Character.distribution ν π hπ`; a unitary
additive character `ψ` of `F`; a linear map `P` from tests on `K × U_K` to tests on `K`; a
distribution `T` on `U_K`; a subgroup `Γ` of `Sˣ`; and a distribution `Dexp` on `S`.

Put `eA = pairingCharacter ψ (regularTraceForm F A)`, the bicharacter `(x, z) ↦ ψ(Tr(x z))` of
`A` for the regular trace, and `eS = pairingCharacter ψ (adjointFixedTracePairing α)`, the
corresponding bicharacter of `S`. The statement asserts the following. Assume:

- `K` is open in `Aˣ` (`hK`), `α x = s x s⁻¹` for all `x ∈ A`, and `α` is semisimple as an
  `F`-linear map;
- the Library's `ExponentialProductStraighteningStatement` holds for `A` and for `S`;
- `π` is irreducible;
- `P` is a test pushforward (`SchwartzBruhat.IsTestPushforward`) of `subgroupSliceConjugation α K
  s` for `ν` tensored with the restriction of `ρ` to `U_K`, and `D ∘ P` is the tensor product of
  integration against `ν` and `T`;
- `Γ` is open in `Sˣ`, `Dexp` is invariant under conjugation by `Γ`, and
  `SubgroupExponentialTestAgreement α K hK Dexp T` holds;
- `eA` and `eS` are self-dual (`heS` for `eS`).

Let `d ∈ F` with `‖d‖ > 1` and `V` an open subset of `S` containing the nilpotent annulus
`nilpotentAnnulus d S` (the nilpotent `x ∈ S` with `1/‖d‖ ≤ ‖x‖ ≤ 1`). Then there is `ε > 0` such
that for every `0 < t ≤ ε` with `t < 1` and the closed ball of radius `t` of `S` contained in
`U` there is `b > 0` with: for every `Z ∈ S` with `‖Z‖ > b` and no nonzero `a ∈ F` with
`a Z ∈ V`, `Dexp` vanishes on `bicharacterFourierSB ρ heS f`, the Fourier transform for `ρ` and
`eS` of the indicator test `f` of the coset `Z + L(S, t)^⊥` of the annihilator of `L(S, t)`
under `eS`. (In the statement `S` carries the second countable topology induced from `A` and the
compact open exhaustion `compactOpenExhaustion_of_ultrametric S`.)

`subgroupDescendedFourierVanishing α K s ν ρ π hπ ψ P T Γ Dexp` proves it when moreover `A` is
proper and a semisimple ring (`IsSemisimpleRing A`).

## The proof

The proof follows the Library's `cyclicDescendedFourierVanishing`.

1. `eS` is invariant under conjugation by `Sˣ` (`adjointFixedTracePairing_conjugation`). The
   Library's `nilpotentOrbitRescaling` gives an open neighbourhood `U₀` of the nilpotent annulus
   and a transfer from orbit points to their centres. `subgroupCompactTraceLocalization`, applied
   to `U₀`, gives `εLoc` and `bLoc`; the Library's `exponentialCongruenceHaar` for `S` gives
   exponential charts below `εExp`; the Library's `normUnitOrbitCharacter` for `S` gives `c ≥ 1`
   and `εOrb`; the chart agreement gives `εAgree`; and `exists_normUnitCongruence_subset_subgroup`
   (module `SubgroupCompactDescent`), applied to `K ≤ Aˣ` and to `Γ ≤ Sˣ`, gives `εK` and `εΓ`.
   Then `ε` is the minimum of `εAgree`, `εExp`, `εLoc`, `εOrb`, `εK` and `εΓ / c`.
2. For `t ≤ ε`, `normUnitCongruence t ⊆ K`, and `B = normUnitCongruence (c t)` of `Sˣ` lies in
   `Γ`, so `Dexp` is invariant under `B`. Conjugation by `B` preserves norms
   (`norm_conjugation_eq_of_mem_normUnitCongruence`) and hence `L(S, t)`. The transfer of step 1
   for `B`, the annihilator of `L(S, t)` and `bLoc` gives `b`.
3. Given `Z`, `normUnitOrbitCharacter` gives the orbit `O` of the characters of `Z` under `B` and
   a smooth finite-dimensional representation `τ` of `normUnitCongruence t` with the exponential
   trace formula. By `subgroupExponentialTraceFourier`, a nonzero value of `Dexp` on the Fourier
   coset test would give a nonzero value of `T` on the compact trace test of `τ`. Then
   `subgroupCompactTraceLocalization` gives `Y` in the coset orbit of `Z` that rescales into
   `U₀` when large; the transfer gives a nonzero multiple of `Z` in `V`, a contradiction.

## Origin

This is the large-frequency vanishing step in the proof of Clozel's Lemma 12 in Clozel,
*Characters of non-connected, reductive p-adic groups*, Canad. J. Math. 39 (1987), §§3.4 and
3.7, Lemmas 6 and 12, printed pp. 155 and 162–165
(https://doi.org/10.4153/CJM-1987-008-3), in the norm congruence form of the Library's
`cyclicDescendedFourierVanishing`. Here the group is the open subgroup `K` itself, and the
invariance of the additive distribution is only assumed under an open subgroup of the units of
the centralizer, which suffices because the orbit in the evaluation step is an orbit of a small
norm congruence level.
