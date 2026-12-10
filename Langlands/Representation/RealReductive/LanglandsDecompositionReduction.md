# The Langlands decomposition from the connectedness of torus centralizers

This module proves `LanglandsDecompositionReductionStatement`: the theorem
`langlandsDecomposition_of_torusCentralizer` derives
`LanglandsDecompositionStatement.{u, v}` from `TorusCentralizerStatement.{u, v}`.
For a linear real reductive group `R` of inner type and a parabolic pair `P`
with split part `𝔞`, it proves the four clauses one by one:

1. `ParabolicPair.inductionSubgroup_eq_parabolicSubgroup`: the induction
   subgroup `P_A` is the parabolic subgroup `P`;
2. `ParabolicPair.leviSubgroup_eq_inf_map_cartan`: the Levi subgroup
   `Z_G(A) = P.leviSubgroup` is `P ∩ θ(P)`, with `θ = R.cartan`;
3. `ParabolicPair.leviGroup_isInnerType` (module `LeviInnerType`): the Levi
   group `P.leviGroup` is of inner type;
4. `ParabolicPair.leviGroup_isConnectedRealPoints` (module `LeviInnerType`):
   `P.leviGroup` has connected real points when `R` has.

Clauses 1–3 use the first conjunct `AdjointTorusCentralizerStatement` of
`TorusCentralizerStatement`; clause 4 uses the second conjunct
`HullTorusCentralizerStatement`.

## Auxiliary results

* `RealReductiveGroup.ad_cartan_dagger`: `Ad(θ g)(x†) = (Ad(g) x)†`, because
  the image of `θ g` in `𝔸ˣ` is `((g)†)⁻¹`.
* `ParabolicPair.leviSubgroup_le_parabolicSubgroup` and
  `ParabolicPair.nilradicalSubgroup_le_parabolicSubgroup`: `Z_G(A)` and `N`
  lie in `P`, by the inclusion `P_A ≤ P` from `centralizerRealReductive`.
* `ParabolicPair.cartan_mem_leviSubgroup` and
  `ParabolicPair.leviSubgroup_le_map_cartan`: `Z_G(A)` is `θ`-stable, because
  `𝔞` is `†`-fixed and by `ad_cartan_dagger`; hence `Z_G(A) ≤ θ(P)`.
* `ParabolicPair.ad_eq_self_of_mem_nilradicalSubgroup`: if `n ∈ N`, `H ∈ 𝔩`
  and `Ad(n) H ∈ 𝔩`, then `Ad(n) H = H`. Let `u` be the image of `n` in `𝔸`
  and `q` the regular unit of `P`. Then `u - 1` lies in the space
  contracted by conjugation with `q` (from
  `toUnits_mem_contractUnits_of_mem_nilradicalSubgroup`), and

  ```
  H - Ad(n) H = Ad(n) H (u - 1) - (u - 1) H.
  ```

  Both terms are products of `u - 1` with an element of `𝔩` commuting with
  `q`, so `H - Ad(n) H` lies in the contraction space
  (`mul_mem_contractionSpace_of_commute`,
  `mem_contractionSpace_mul_of_commute`). It also commutes with `q`, so it is
  `B`-orthogonal to itself (`involutionTraceForm_eq_zero_of_commute`) and
  vanishes. As in `ParabolicCompactLevi`, the normed-algebra instances on `𝔸`
  are local instances of low priority in a section.

## Clause 1: `P_A = P`

The inclusion `P_A ≤ P` is part of `centralizerRealReductive`. Conversely,
`ParabolicPair.exists_eq_mul_mul_leviSubgroup` writes `g ∈ G` as `k z n` with
`k ∈ K`, `z ∈ Z_G(A)` and `n ∈ N`. If `g ∈ P`, then `k = g (z n)⁻¹ ∈ P`, so
`k ∈ K ∩ P`. By `ParabolicPair.mem_leviSubgroup_of_mem_maximalCompact` (module
`ParabolicCompactLevi`, which uses `AdjointTorusCentralizerStatement` and the
inner type of `R`), `k ∈ Z_G(A)`. Hence `g` lies in
`P_A = Z_G(A) ⊔ N`.

## Clause 2: `Z_G(A) = P ∩ θ(P)`

`Z_G(A) ≤ P ∩ θ(P)` by the auxiliary results. Conversely, let
`g ∈ P ∩ θ(P)`. By clause 1, `g ∈ P_A`. By `centralizerRealReductive`, the
underlying set of `Z_G(A) ⊔ N` is the product set `Z_G(A) N`, so `g = z n`.
Then `n = z⁻¹ g ∈ θ(P)`, so `θ n ∈ P`. For `H ∈ 𝔞 ⊆ 𝔩`, `Ad(n) H ∈ 𝔭` because
`n ∈ P`, and `(Ad(n) H)† = Ad(θ n)(H†) ∈ 𝔭` because `θ n ∈ P` and `𝔩† = 𝔩`.
So `Ad(n) H ∈ 𝔭 ∩ 𝔭† = 𝔩` (`mem_leviLie_of_mem_parabolicSubalgebra`), and
`ad_eq_self_of_mem_nilradicalSubgroup` gives `Ad(n) H = H`. Hence
`n ∈ Z_G(A)` and `g = z n ∈ Z_G(A)`.

## Clauses 3 and 4, and the main theorem

These are `ParabolicPair.leviGroup_isInnerType` and
`ParabolicPair.leviGroup_isConnectedRealPoints` of `LeviInnerType`.
`langlandsDecomposition_of_torusCentralizer` introduces the hypothesis
`TorusCentralizerStatement` and the data of `LanglandsDecompositionStatement`,
and assembles the four clauses.

## Sources

The decomposition is that of Clozel–Delorme, *Le théorème de Paley–Wiener
invariant pour les groupes de Lie réductifs. II* (1990), §1.2, printed p. 197,
for groups in Harish-Chandra's class, and of Knapp, *Representation Theory of
Semisimple Groups* (1986), §V.5, (5.7) and (i)–(iii), printed p. 133, for
linear connected semisimple groups. The input
`TorusCentralizerStatement` records two forms of Borel, *Linear Algebraic
Groups*, second enlarged edition (1991), Corollary 11.12, printed p. 152. The
Lean proof follows its own route through the contraction spaces and trace-form
orthogonality of the Library's parabolic modules, not the proofs in these
sources.
