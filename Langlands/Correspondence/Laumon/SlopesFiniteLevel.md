# The slope summands at a finite level

Laumon 1987, (2.1.2.3)–(2.1.2.5), p. 152: wild inertia acts on an ℓ-adic representation through
a finite Galois group, and the slope decomposition comes from the upper ramification groups of
that finite group. The `Slopes` module defines the summands `slopeSummand f A μ` with the
absolute upper groups and the summands `finiteSlopeSummand f L A μ` with the groups of a finite
level `L`. This module shows that the two agree at every level `L` through which the action of
wild inertia factors. It also shows that the summands form an internal direct sum with finitely
many nonzero members. The Herbrand indexing follows Serre, *Local Fields*, Chapter IV, §3.

Notation: `K` is a nonarchimedean local field, `Ω` a separable closure, `P = localWildInertia K Ω`
wild inertia, `G^v = localAbsoluteUpperRamificationGroup K Ω v` and
`G^{μ+} = upperPlusRamificationGroup K Ω μ`. For a finite Galois subextension `L`,
`res_L = absoluteFiniteRestriction K Ω L`, `φ` and `ψ` are the Herbrand functions of `L/K`, and
`Gal(L/K)_j` is the integer lower group `lowerRamificationGroupInt (localTopologicalData K L) K j`.
A group `H` maps to the Galois group by `f`. Two hypotheses recur:

- `hP : localWildInertia K Ω ≤ f.range`, so that `f(H)` contains wild inertia;
- `hL`: every `h : H` with `f h ∈ P` and `res_L (f h) = 1` acts trivially, so the action of
  wild inertia factors through `L`.

## Lower groups of wild inertia

- `finiteLevelLowerGroup K Ω L j` is `P_j = P ∩ res_L⁻¹ (Gal(L/K)_j)` for an integer `j`.
  `finiteLevelLowerGroup_le`: `P_j ≤ P`. `finiteLevelLowerGroup_antitone`: `P_j` decreases
  with `j`.
- `finiteLevelLowerGroup_one`: `P_1 = P`, because `res_L(P) = Gal(L/K)_1`
  (`map_localWildInertia`).
- `map_finiteLevelLowerGroup`: `res_L(P_j) = Gal(L/K)_j` for `j ≥ 1`.
- `finiteLevelUpperGroup_eq`: the group `finiteLevelUpperGroup K Ω L v` of `Slopes`, which is
  `P ∩ res_L⁻¹ (Gal(L/K)^v)`, equals `P_{⌈ψ v⌉}` by definition, since `Gal(L/K)^v` is the
  integer lower group of index `⌈ψ v⌉`. `finiteLevelUpperGroup_herbrandPhi`: at `v = φ(j)`
  it is `P_j`.
- `iSup_finiteLevelUpperGroup_gt`: `⨆_{v > μ} finiteLevelUpperGroup K Ω L v = P_{⌊ψ μ⌋ + 1}`.
- `map_localAbsoluteUpperRamificationGroup_eq_map`: for `v > 0`, `G^v` and `P_{⌈ψ v⌉}` have the
  same restriction to `L`, namely `Gal(L/K)_{⌈ψ v⌉}`; here `⌈ψ v⌉ ≥ 1` because `ψ v > 0`.
- `map_upperPlusRamificationGroup_eq_map`: for `μ ≥ 0`, `G^{μ+}` and `P_{⌊ψ μ⌋ + 1}` have the
  same restriction to `L`, namely `Gal(L/K)_{⌊ψ μ⌋ + 1}`.

## Operators at a finite level

Here `ρ` is a representation of `H` on a vector space over any field `k`, and `hL` is stated
for `ρ`.

- `eq_of_restriction_eq`: if `f h₁` and `f h₂` lie in `P` and have the same restriction to `L`,
  then `ρ h₁ = ρ h₂`. Apply `hL` to `h₁⁻¹ h₂`.
- `finite_image_comap_of_le_localWildInertia`: for a subgroup `S ≤ P`, the set of operators
  `ρ(f⁻¹ S)` is finite. By the previous item it lies in the image of a map defined on the
  finite group `Gal(L/K)`.
- `image_comap_subset_of_map_le`, `image_comap_eq_of_map_eq`: for subgroups `S, S' ≤ P`, if
  `res_L(S) ≤ res_L(S')` then `ρ(f⁻¹ S) ⊆ ρ(f⁻¹ S')`, and equal restrictions give equal sets
  of operators. These use `hP` to lift elements of `S'` to `H`.

## Slope summands

Here `A` is a finite-dimensional representation of `H` over `PadicAlgCl ℓ`, with `hP` and `hL`
for `A`.

- `finiteSlopeSummand_eq_slopeSummand`: `finiteSlopeSummand f L A μ = slopeSummand f A μ` for
  every `μ`. For `μ ≤ 0` the two definitions are the same. For `μ > 0` the finite-level
  summand is `V^{f⁻¹ P_{⌊ψ μ⌋ + 1}} ∩ I(f⁻¹ P_{⌈ψ μ⌉})`, where `I(S)` is
  `Representation.Coinvariants.ker` of the restriction to `S`. Fixed vectors and `I(S)` depend
  only on the set of operators through which `S` acts (`fixedVectors_eq_of_image_eq`,
  `coinvariantsKer_eq_of_image_eq` of `Langlands.Representation.FiniteImageSplitting`). By the
  restriction formulas above, `G^{μ+}` acts through the same operators as `P_{⌊ψ μ⌋ + 1}`, and
  `G^μ` through the same operators as `P_{⌈ψ μ⌉}`. Both groups lie in `P`: `G^{μ+}`, the
  closure of `⨆_{w > μ} G^w`, by
  `closure_iSup_localAbsoluteUpperRamificationGroup_le_localWildInertia`, and `G^μ` by
  `localAbsoluteUpperRamificationGroup_le_localWildInertia`.
- `isInternal_finiteSlopeSummand` (only `hL`): the finite-level summands form an internal direct
  sum, and only finitely many are nonzero. Put `Z_j = f⁻¹ P_j`. Each `Z_j` acts through finitely
  many operators, and `PadicAlgCl ℓ` has characteristic zero, so `V = V^{Z_j} ⊕ I(Z_j)`
  (`isCompl_fixedVectors_coinvariantsKer`). The chain lemma
  `Langlands.ComplementChain.isInternal_of_chain` applies to `a n = V^{Z_{n+1}}`, to `b 0 = V`
  and `b n = I(Z_n)` for `n ≥ 1`, with positions `g n = φ(n)` and length
  `N = ramificationCutoff`. Here `a` increases, `b` decreases, `a n` and `b (n + 1)` are
  complements, and `a N = V`. The last holds because `Gal(L/K)_{N+1}` is trivial
  (`lowerRamificationGroupInt_eq_bot_of_cutoff`), so `Z_{N+1}` acts trivially by `hL`. The
  summand at `φ(0) = 0` is `V^{Z_1} = V^P`. For `n ≥ 1` the summand at `φ(n)` is
  `V^{Z_{n+1}} ∩ I(Z_n)`, since `⌊ψ φ(n)⌋ + 1 = n + 1` and `⌈ψ φ(n)⌉ = n`. The other summands
  vanish. For `x < 0` this holds by definition. For `x > 0` not of the form `φ(n)`, the number
  `t = ψ x` is not an integer, so `⌈t⌉ = ⌊t⌋ + 1`, and the summand `V^{Z_{⌈t⌉}} ∩ I(Z_{⌈t⌉})`
  is `0` by complementarity.
- `isInternal_slopeSummand`, `slopeSupport_finite`: the slope summands form an internal direct
  sum, and the set of slopes `slopeSupport f A` is finite. These follow from the previous item
  and the comparison.
