# Laumon's Swan conductor as a finite-level sum over lower ramification groups

Module `Langlands.Correspondence.Laumon.LadicSwanFiniteLevelSum`.

Laumon's Swan conductor `ladicSwan f A = Σ_λ λ · dim A_λ` (Laumon 1987, (2.1.2.5), p. 152;
module `Langlands.Correspondence.Laumon.Slopes`) is defined from the slope summands of the
absolute upper ramification filtration. This module shows that at a finite Galois level `L`
through which wild inertia acts, it is the Swan conductor of the finite level in Serre's lower
numbering (Serre, *Local Fields*, VI §2, Proposition 2 and Corollary 1', pp. 100–101): a sum of
codimensions of fixed spaces weighted by the orders of the lower ramification groups.

## Notation

`K` is a nonarchimedean local field (`IsNonarchimedeanLocalField`, either characteristic),
`Ω` a separable closure, `P = localWildInertia K Ω`, `L` a finite Galois subextension
(`FiniteGaloisIntermediateField K Ω`) and `T = localTopologicalData K L`. For `j : ℕ`,
`G_j = lowerRamificationGroup T K j` is the `j`-th lower ramification group of `Gal(L/K)` and
`|G_j| = lowerGroupOrder T K j`; `P_j = finiteLevelLowerGroup K Ω L j` is
`P ∩ res_L⁻¹ (G_j)` (module `Langlands.Correspondence.Laumon.SlopesFiniteLevel`). A group `H`
maps to `Gal(Ω/K)` by `f`, and `A` is a finite-dimensional representation of `H` over
`PadicAlgCl ℓ`.

## Main result

`Langlands.Henniart.Laumon.ladicSwan_eq_sum_finiteLevelLowerGroup`: assume

- `hP : localWildInertia K Ω ≤ f.range`;
- `hL`: every `h : H` with `f h ∈ P` and trivial restriction to `L` acts trivially on `A`
  (wild inertia acts on `A` through `Gal(L/K)`);
- `hN : lowerRamificationGroup T K N = ⊥` for some `N : ℕ`.

Then, in `ℝ`,

`ladicSwan f A = Σ_{j ∈ Finset.Ico 1 N} (|G_j| / |G_0|) · (dim A − dim A^{f⁻¹ P_j})`.

No continuity of `A` is assumed: `hL` replaces it. The positive-index groups `P_j` are used
rather than `G_j` because `A` need not factor through `Gal(L/K)`; only the action of wild
inertia does, and `P_j` restricts onto `G_j` for `j ≥ 1`.

## Auxiliary results

- `sum_Ico_partialSum_mul_sub` (Abel summation): for `w d : ℕ → ℝ` and `M : ℕ`,
  `Σ_{1 ≤ n < M} (Σ_{1 ≤ i ≤ n} w i) (d (n + 1) − d n) = Σ_{1 ≤ j < M} w j (d M − d j)`.
- In `Langlands.Ramification.Local`, for any realization `T` of a finite extension:
  `lowerRamificationGroupInt_natCast` (the integer-indexed group at `n : ℕ` is the lower group
  `G_n`), `lowerRamificationGroupInt_of_neg` (at a negative index it is the whole group), and
  `herbrandPhi_natCast_eq_sum_Ico`: `φ(n) = Σ_{1 ≤ i ≤ n} |G_i| / |G_0|` (Serre IV §3).
- `finiteSlopeSummand_herbrandPhi`: for `n ≥ 1`, the finite-level slope summand at `φ(n)` is
  `A^{f⁻¹ P_{n+1}} ∩ I(f⁻¹ P_n)`, where `I(S)` is the coinvariant kernel
  `Representation.Coinvariants.ker` of the restriction to `S`.
- `isCompl_finiteLevelLowerGroup` (with `hL`): `A = A^{f⁻¹ P_j} ⊕ I(f⁻¹ P_j)`.
- `finiteSlopeSummand_eq_bot_of_forall_ne` (with `hL`): the finite-level summand at a positive
  slope that is no value `φ(n)`, `n ∈ ℕ`, is zero.
- `finrank_finiteSlopeSummand_herbrandPhi_add` (with `hL`): for `n ≥ 1`,
  `dim (summand at φ(n)) + dim A^{f⁻¹ P_n} = dim A^{f⁻¹ P_{n+1}}`.
- `fixedVectors_finiteLevelLowerGroup_eq_top` (with `hL`): if `G_N = 1` then `f⁻¹ P_j` acts
  trivially for every integer `j ≥ N`.

## Proof

By `finiteSlopeSummand_eq_slopeSummand` (module `SlopesFiniteLevel`), the slope summands are the
finite-level summands. These are zero at negative slopes by definition, and the slope `0`
carries weight `0`. A positive slope `x` that is no value `φ(n)` has non-integral `t = ψ(x)`, so
`⌈t⌉ = ⌊t⌋ + 1` and the summand `A^{f⁻¹ P_{⌈t⌉}} ∩ I(f⁻¹ P_{⌈t⌉})` vanishes by the
decomposition `A = A^{f⁻¹ P_j} ⊕ I(f⁻¹ P_j)` (`isCompl_fixedVectors_coinvariantsKer`, from the
finite image of `f⁻¹ P_j` and characteristic zero). The same argument appears in the proof of
`isInternal_finiteSlopeSummand`.

At `φ(n)`, `n ≥ 1`, write `F = A^{f⁻¹ P_n}`, `C = A^{f⁻¹ P_{n+1}}` and `I = I(f⁻¹ P_n)`. Then
`F ≤ C`, and the modular law (`sup_inf_assoc_of_le`) with `F ⊔ I = ⊤` and `F ⊓ I = ⊥` gives
`F ⊔ (C ⊓ I) = C` and `F ⊓ (C ⊓ I) = ⊥`, so `dim (C ⊓ I) = dim C − dim F`
(`Submodule.finrank_sup_add_finrank_inf_eq`). For `n ≥ N` both groups act trivially and the
summand has dimension `0`. Hence the finite sum defining `ladicSwan` is
`Σ_{1 ≤ n < N} φ(n) (d_{n+1} − d_n)` with `d_j = dim A^{f⁻¹ P_j}`, the map `n ↦ φ(n)` being
injective (`herbrandPhi_strictMono`). With `φ(n) = Σ_{1 ≤ i ≤ n} |G_i| / |G_0|` and `d_N = dim A`,
Abel summation turns it into `Σ_{1 ≤ j < N} (|G_j| / |G_0|) (dim A − d_j)`.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987) (`laumon-1987-fourier-weil`), (2.1.2.2)–(2.1.2.5), p. 152:
  wild inertia acts through a finite quotient, the slope decomposition and `s(V)`.
- J.-P. Serre, *Local Fields*, GTM 67, Springer, 1979 (`serre-1979-local-fields`): IV §3,
  pp. 73–74 (the Herbrand function `φ` and upper numbering) and VI §2, Proposition 2 and
  Corollary 1', pp. 100–101: the Artin conductor of a representation of a finite Galois group
  is the weighted sum `Σ_{j ≥ 0} (|G_j| / |G_0|) (dim V − dim V^{G_j})` of codimensions of fixed
  spaces, and removing the term `j = 0` (the tame part `dim V − dim V^{G_0}`) gives the Swan
  conductor `Σ_{j ≥ 1} (|G_j| / |G_0|) (dim V − dim V^{G_j})`. The identity of this module is
  the classical expression of the Swan conductor through the upper breaks, written for the
  subgroups `P_j` of wild inertia.

## Imports

`Langlands.Correspondence.Laumon.SlopesFiniteLevel`. Every declaration depends at most on
`propext`, `Classical.choice` and `Quot.sound`.
