# Zero root values at multipliable simple roots of a compatible pinning

Lean module: `Langlands.Geometry.Building.QuasiSplitChevalleyMultipliableZeroValue`.

## Setting

The setting is that of `QuasiSplitChevalleyZeroValueAssembly`:
- `v` is a surjective integer valuation of `k` with henselian valuation ring, and `K/k` is
  finite Galois;
- `B : IntegerValuationBuildingData v G` is building data;
- `P` is a Galois-compatible pinning whose closed torus `T` represents the centralizer of
  `B.S`;
- `s : B.S → T` is the factor of `B.i` through `T`;
- `o = B.chevalleyPoint hv hH P hj hjc` is the Chevalley point;
- `o_K = henselianSplitChevalleyOrigin hv hH P` is the split Chevalley origin over `K`;
- `ω` is the henselian valuation of `K` (`henselianSeparableAddValuation v hH K`).

The module treats a simple root `α₀` of the pinning whose restriction `a` has `2a` a relative
root (type R2). It constructs a rational point of `U_a(k)` of value zero at `o`.

The multipliable root group is described in Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), (2.7.2) and (2.9.3). Let `β` be a root of `T_K` lifting `a`, and `β'` a
Galois conjugate with `β + β'` a root, a lift of `2a`. Then `U_a` is described by the upper
unipotent matrices `[[1, q₁, q₂], [0, 1, q̄₁], [0, 0, 1]]` of the quasi-split special unitary
group `SU₃`. This `SU₃` is defined over the field of the merged root `β + β'`. The entries
`q₁`, `q₂` lie in the field of `β`, a separable quadratic extension of that field, and `q̄` is
its conjugation.

The adjusted jump lattice `J_a = (v_a/2) ℤ` of type R2 (KP Fact 6.5.1(2) and (3); normalized
form in KP Corollary 3.2.4) gives a rational parameter `(q₁, q₂)` with `ω(q₂) = 0`. That lattice
is the first component of the published `quadraticChevalleyJumps`. This module realizes the
matrix of these entries in `G` through the `A₂` pieces of the pinning over `a`.

## Algebraic preliminaries

- `base_mem_support_of_height_eq_one B h`: a root of height one for a base of an integral root
  pairing is simple. Write the root as a natural or negative natural combination of simple roots
  (`exists_root_eq_sum_nat_or_neg`). Height one forces a single coefficient equal to `1`.
- `exists_parameter_second_eq_zero ω step e hstep he hinv hL hE`. Let `L/E` be a separable
  quadratic extension and `ω` a conjugation-invariant valuation of `L`. Assume the value set of
  `ω` on `L` is `step ℤ` and on `E` is `e · step ℤ` with `e ∈ {1, 2}`. Then some rational
  parameter `(q₁, q₂)` (`SU3Root.rationalParameters`: `q₂ + q̄₂ = q₁ q̄₁`) has `ω(q₂) = 0`.
  - A trace-one element `t` of maximal value exists
    (`exists_maximal_traceOne_of_integer_values`, after rescaling `ω` by `step⁻¹`). So `μ`, the
    supremum of the values of trace-one elements (`SU3Root.mu`), equals `ω(t) ∈ step ℤ`.
  - By the published `quadraticChevalleyJumps`, the adjusted jump values `ω(q₂)/2 - μ/2` of the
    rational parameters form `(step/2) ℤ`. So `-μ/2` is attained, which means `ω(q₂) = 0`.
- `exists_galois_parameter_eq_zero hv hH P B hj hjc h hmu`. Let `β`, `β'` be partner roots of
  `T_K` (`RootPartnerFields.IsRootPartner`: Galois conjugate, distinct, with root sum `β + β'`).
  There are `q₁, q₂` in the field `rootOrbitField β` with:
  - `q₂ + σ q₂ = q₁ · σ q₁` for every Galois element `σ` with `σ • β = β'`;
  - `ω(q₂) = 0`.

  The field of `β` is a separable quadratic extension of the field of `β + β'`
  (`RootPartnerFields.isQuadraticExtension`). Its conjugation is any such `σ`
  (`RootPartnerFields.conjugation_apply`). The value sets have the required shape by
  `henselianValueStep_spec`, `exists_quadraticRootFieldRamificationIndex` and
  `quadraticBaseValueSet_eq`. Apply the previous lemma.

## The base element

- `pairSL3_upperTernary hAdj x hab hba s z y`: let `e₁`, `e₂` be adjacent simple roots of a
  split pinning (pairings `-1`). The homomorphism `SL₃ → G` of the pair
  (`SplitPinning.pairSL3`) maps `upperTernary s z y` to
  `x_{e₁}(s) · [x_{e₂}(1), x_{e₁}(-(z - s y))] · x_{e₂}(y)`. Here `[g, h] = g h g⁻¹ h⁻¹`, and
  `x_e` is the rational point of the normalized root map. Proof: `upperTernary_eq_mul` and
  `upperTernary_corner` (module `TernaryUpperUnipotent`), then `pairSL3_left`, `pairSL3_right`
  and `rootSL2_upper`.
- `pairing_action_action P σ e₁ e₂`: the Galois action on the simple roots of `P` preserves
  pairings (`IsRootDatumOf.galoisRootIndexEquiv_pairing`, `rootIndexAction_simple`).
- `rationalConjugate_pairSL3_upperTernary P hAdj hab hba q₁ q₂ σ₀ hH g hg`. Let `A`, `B` be
  adjacent simple roots of `P`, and `q₂ + σ₀ q₂ = q₁ σ₀ q₁`. Suppose the Galois element `g`
  does one of the following:
  - it fixes `A` and `B` and the entries `q₁`, `q₂`, `σ₀ q₁`;
  - it swaps `A` and `B` and maps `q₁ ↦ σ₀ q₁`, `q₂ ↦ σ₀ q₂`, `σ₀ q₁ ↦ q₁`.

  Then `g` fixes `pairSL3 A B (upperTernary q₁ q₂ (σ₀ q₁))`. The published
  `pairSL3_rationalConjugate` moves `g` to the roots and entries (`map_upperTernary`). In the
  swapped case, `pairSL3_swap` and `outer_upperTernary` reduce the claim to
  `q₁ σ₀ q₁ - σ₀ q₂ = q₂`.

## Values of piece triples

- `transportPieceFamily P t F`: a `PieceFamily` of the pinned root datum restricted along
  `P.restrictMap t`, viewed as a piece family of the transported root datum of `T_K` restricted
  along `t_K` (`restrictMap_comp_root`, `transportedRootDatum_root`).
- `torusRestricted_tripleProd_eq_zero hv hH P t hE hSK ha0 haK hline F hr x z y hx hz hy hxv hzv
  hyv`. Let `F` be a nonempty piece family over a multipliable line through `a ≠ 0`. Take
  points:
  - `x l` in the root groups of `T_K` at the roots `lq l`, with value `≥ 0` at `o_K`;
  - `y l` at the roots `lp l`, with value `≥ 0`;
  - `z l` at the merged roots `lm l`, with value `0`.

  Then the torus restriction of `o_K` at `a` takes the value `0` on `F.tripleProd x z y`. This
  is the published `PieceFamily.tripleProd_value` for the transported family, with level
  `c = 0`. Its hypotheses come from `enum_injective` and `range_enum`.

## The main construction

- `IntegerValuationBuildingData.exists_multipliable_simple_pair P B hj hjc α₀ a hα₀ h2`. If a
  simple root `α₀` restricts to `a` and `2a` is a relative root, there are distinct simple roots
  `pA`, `pB` restricting to `a` and a root `m₀` with `root m₀ = root pA + root pB`.
  - A root `r₂` over `2a` has height two, by the adapted cocharacter of
    `exists_adaptedCocharacter`.
  - So `r₂ = m + j` with `j` simple and `m` of height one, hence simple
    (`base_mem_support_of_height_eq_one`).
  - The restrictions `c`, `d` of `m`, `j` are simple relative roots for the adapted cocharacter,
    and so is `a`. From `c + d = 2a`, linear independence of the simple relative roots
    (`linearIndependent_simpleRelativeRoots`) gives `c = d = a`.
  - `m ≠ j`, because `2 • root j` is not a root (`nsmul_notMem_range_root`).
- `IntegerValuationBuildingData.hasZeroRootValue_chevalleyPoint_of_simple_of_two_mem hv hH P B
  hj hjc α₀ a hα₀ h2`. Under the same hypotheses, `o` has a zero root value at `a`; this is the
  first disjunct of the conclusion.
  1. Take `pA`, `pB`, `m₀` from the previous lemma. The roots over `a` are organized into the
     `A₂` pieces of the Galois orbit of `m₀`, with Galois-compatible merged-root data `M`
     (`exists_mergedPieces`).
  2. At the base piece `c₀ = basePair m₀`, put `A = pairB pB c₀` and `B = pairA pA c₀`. Their
     pairings are `-1` (`pair_pairings`), and a Galois element `σ₀` maps `A` to `B`
     (`exists_action_eq_of_restrict_eq`). The transported roots `βA`, `βB` are partner roots
     with sum the root of `c₀`.
  3. `exists_galois_parameter_eq_zero` gives `q₁`, `q₂` in the field of `βA`, with
     `q₂ + σ₀ q₂ = q₁ σ₀ q₁` and `ω(q₂) = 0`. Galois elements that agree on `βA` agree on that
     field (`mem_rootOrbitField_iff`).
  4. Let `t₀ = -(q₂ - q₁ σ₀ q₁)`. The commutator `y₀ = [x_B(1), x_A(t₀)]` lies in the root
     group of `c₀` (`piece_commutator_mem_pq`), so `y₀ = (M c₀).xAlpha(w)` for some `w`
     (`RootParametrization.exists_rationalPoint_eq`). By `pairSL3_upperTernary` the base triple
     `pieceTriple pA pB M c₀ q₁ w (σ₀ q₁)` equals `pairSL3 A B (upperTernary q₁ q₂ (σ₀ q₁))`.
  5. Every Galois element `g` fixing `c₀` either fixes or swaps `A` and `B` (`pair_orient`). By
     step 3 it acts on `q₁`, `q₂`, `σ₀ q₁` as in `rationalConjugate_pairSL3_upperTernary`, so it
     fixes the base triple.
  6. The published `exists_rootGroupPoint_pieceTriple` gives `X ∈ U_a(k)` whose scalar
     extension is the product of the Galois transports of the base triple over all pieces.
     These factors are `x_{pairB c}(τ q₁) · (M c).xAlpha(τ w) · x_{pairA c}(τ σ₀ q₁)`, with
     `τ = transportElement c`.
  7. The value of `o` at `X` is the torus restriction of `o_K` at this product
     (`RootFunctionFamily.fieldRestrict_apply`). `torusRestricted_tripleProd_eq_zero` applies:
     - Memberships move from the pinned torus to `T_K` by `rootGroupPoints_transport_iff`.
     - The simple factors have values `ω(τ q₁) = ω(q₁)` and `ω(τ σ₀ q₁) = ω(q₁)`
       (`chevalleyOrigin_value`, `chevalleyApartmentOrigin_normalizedRootValue`,
       `henselianSeparableAddValuation_invariant`). These are `≥ 0`, because
       `2 ω(q₁) = ω(q₂ + σ₀ q₂) ≥ 0`.
     - The merged factor at `c` is the Galois conjugate of `y₀` by `τ` (Galois compatibility of
       `M`, `transportElement_smul`). `o_K` is Galois invariant
       (`galoisAction_henselianSplitChevalleyOrigin`, `transportedRoot_rootIndexAction`), so
       its value is that of `y₀`.
     - By the published `piece_val_commutator` at the pinned Chevalley origin, the value of
       `y₀` is `ω(t₀) + ω(1) = ω(σ₀ q₂) = ω(q₂) = 0`.
