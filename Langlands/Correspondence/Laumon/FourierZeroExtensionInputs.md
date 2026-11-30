# The inputs of the transform of an extension by zero

The module `Langlands.Correspondence.Laumon.FourierZeroExtensionInputs` states the facts used to
derive `Langlands.Henniart.Laumon.FourierZeroExtensionRanksStatement` (module
`Langlands.Correspondence.Laumon.FourierRanks`) besides the statements of the Library it names.
It also states that all these together imply that statement. It states propositions and proves
nothing.

The source is G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), Corollaire (2.3.1.3), p. 159, which Laumon
deduces from Proposition (2.3.1.1), pp. 158–159, and Corollaire (2.3.1.2), p. 159. Throughout,
`k` is a finite field, `ℓ ≠ char k` a prime, `ψ ≠ 1` an additive character of `k` with values in
`Q̄_ℓ = PadicAlgCl ℓ`, `A = fourierLine k` the affine line, `𝔾_m = gmOpen k` the punctured line
`x ≠ 0`, `j : 𝔾_m → A` the inclusion, and `F` a lisse sheaf on `𝔾_m`. As in `FourierRanks`,
`K = j_!F[1]` is `zeroExtendedShift k ℓ F`, `K' = FTψ(K)` is its arithmetic transform
`boundedConstructibleArithmeticFourier k ℓ ψ`, `M = K'[-1]`, and `V = infinityMonodromy k ℓ K (-1)`
is the local monodromy of `𝓗⁻¹K` at `∞`. The rank `r(F)`, the Swan conductor `s_0(F)` at the
origin and the local terms `r(K)`, `r_z(K)`, `s_z(K)`, `a_z(K)` are those of the module
`Langlands.Correspondence.Laumon.EulerPoincare` (`lisseRank`, `lissePointSwan`, `genericRank`,
`stalkRank`, `localSwanTerm`, `totalConductor`).

## The statements

The first four statements are stated more generally than for `A` and `𝔾_m`.
`ZeroExtensionPerverseStatement` and `PerverseLisseOpenStatement` concern a smooth curve `X`
over `k`: an integral scheme, separated, quasi-compact, locally of finite type and smooth of
relative dimension `1` over `k`. `ZeroExtensionPullbackStatement` concerns any `X` separated,
quasi-compact and locally of finite type over `k`, and `LisseMonodromyRankStatement` any
integral scheme `Y`. In every row `j : U → X` is the inclusion of an open.

| Declaration | Content | Source |
| --- | --- | --- |
| `ZeroExtensionPerverseStatement` | for a lisse sheaf `F` on an open `U` of `X`, the Weil realization of `j_!F[1]` is perverse (`WeilComplex.IsCurvePerverse`) | the description of perverse sheaves on a curve used in Laumon's proof of Lemme (2.2.1.1), p. 155, after [BBD] (4.0) |
| `PerverseLisseOpenStatement` | a complex on `X` with perverse Weil realization that is lisse at every closed point of an open `U` (`IsLisseAtPoint`) has cohomology sheaves lisse on `U` and zero on `U` outside degree `-1`; likewise on all of `X` when it is lisse at every closed point of `X` | Laumon, Lemme (2.2.1.1), p. 155, and the open of lissity of a perverse sheaf in (2.3.1), p. 157 |
| `ZeroExtensionPullbackStatement` | for `F` lisse on an open `U` of `X` and any `h : T → U`, the pullback along `h ≫ j` of `𝓗ⁿ(j_!F)` is zero for `n ≠ 0` and isomorphic to `h^*F` for `n = 0` | `j^* j_! F ≅ F` and exactness of `j_!`; Laumon, (2.3.1), p. 157, `F = 𝓗⁻¹(K)\|U` |
| `LisseMonodromyRankStatement` | for `F` lisse on an integral scheme `Y` and a point `g : Spec K → Y` with values in a field, the monodromy representation of `Gal(Ω/K)` on the stalk of `g^*F` has dimension `lisseRank ℓ Y F` | the rank comparison for a lisse sheaf on an integral scheme at a field-valued point; Laumon, (2.2.1), p. 155, states it for the local monodromy `F_{η̄_x}`, the stalk at the geometric generic point of the henselian trait at `x`: its rank is the generic rank `r(F)` |
| `FourierZeroExtensionInfinitySlopeBaseChangeStatement` | for a finite extension `k ⊂ k₁` and a complex `K` on `A`, the slope summands at `∞` of `𝓗ⁿ` of the pullback `K_{k₁}` have the same dimensions as those of `𝓗ⁿK` | Laumon, (2.1.1), p. 151, and (2.1.2.3)–(2.1.2.5), p. 152 |
| `TameZeroSwanStatement` | if `F` is tame at `0` (`IsTameLisseAt k ℓ .zero F`), then `s_0(F) = 0` | Laumon, (2.1.4), p. 154 |
| `FourierLineFinitePointsStatement` | the origin of `A` is a closed point of degree `1`, it is the only point of `A` outside `𝔾_m`, and every closed point of `𝔾_m` is `fourierBaseChangePoint k k₁ a₁` for a finite field `k₁ ⊃ k` and `a₁ ∈ k₁`, `a₁ ≠ 0` | — (the points of `Spec k[x]`) |
| `FourierZeroExtensionRanksReductionStatement` | `LocalTermsStatement`, `ZeroExtensionLocalTermsStatement`, `FourierLocalRankStatement`, `FourierLissityAtFinitePointsStatement` and the seven statements above imply `FourierZeroExtensionRanksStatement` | Laumon, Corollaire (2.3.1.3), p. 159 |

**Notes on the statements.**

- `PerverseLisseOpenStatement`. For a perverse `K` on a curve, `𝓗⁰K` has finite support,
  `𝓗⁻¹K` has no nonzero subsheaf of finite support, and the other cohomology sheaves vanish.
  `IsLisseAtPoint` asks that all cohomology sheaves be lisse on a neighbourhood. A lisse sheaf
  with finite support on a nonempty open of the irreducible curve `X` is zero there, so `𝓗⁰K`
  vanishes on `U`. The opens on which `K` is lisse cover the closed points of `U`, hence all of
  `U`, since every nonempty closed subset of `U` contains a closed point.
- `LisseMonodromyRankStatement`. `Y` is connected, so all geometric stalks of `F` have the
  same dimension, the rank `lisseRank ℓ Y F` of the generic geometric stalk.
- `FourierZeroExtensionInfinitySlopeBaseChangeStatement`. The local monodromy at `∞` of `𝓗ⁿ(K_{k₁})` is the
  restriction of that of `𝓗ⁿK` to the absolute Galois group of the unramified extension
  `k₁((1/x))` of `k((1/x))`. The two groups have the same inertia group and the same upper
  ramification groups of index `≥ 0`, so the slope summands have the same dimensions.
- `TameZeroSwanStatement`. A representation on which the wild inertia acts trivially is purely
  of slope `0`, and its Swan conductor is `0`. The hypothesis `IsTameLisseAt k ℓ .zero F` says
  that the wild inertia `endWildInertia k` of the henselian end field `endField k` (the separable
  closure of `k(x)` in `k((x))`) acts trivially on the monodromy of the pullback of `F` along
  `puncturedEndToGm k .zero : Spec (endField k) → 𝔾_m`. Laumon distinguishes the henselian trait
  from its completion ((2.1.1), p. 151). Completion identifies the two wild inertia groups: by
  clause 4 of `henselianCompletionRamification`, `completionRestriction k` maps the wild inertia
  of the completion `k((x))` onto `endWildInertia k`. The conductor `lissePointSwan` is computed
  with a chosen place completion at the origin. The statement compares the henselian tameness
  condition with `lissePointSwan` through that place completion.
- `FourierLineFinitePointsStatement`. The prime `(x)` is the only prime of `k[x]` containing
  `x`. A closed point `z ≠ 0` with residue field `κ(z)` lies under the rational point of
  `A_{κ(z)}` with coordinate the image of `x` in `κ(z)`, which is nonzero.

## The derivation of the corollary

The reduction statement records the following derivation. Here `Σ_x deg(x) a_x(K)` is the sum
over the closed points of `A` in `FourierLocalRankStatement`. `r_I(K)` and `s_I(K)` are the
signed rank and Swan conductor of the part of the local monodromy at `∞` with slopes in `I`
(`infinitySlopeRank`, `infinitySlopeSwan`), and `s_∞(F) = s(V)` is `ladicSwan` of `V`.

1. **Perversity.** `K` is perverse by `ZeroExtensionPerverseStatement` for `X = A` and
   `U = 𝔾_m`. Then `K'` is perverse. The theorem `arithmeticFourierWeilComparison` (module
   `Langlands.Correspondence.Laumon.FourierWeilComparisonProof`) identifies the Weil
   realization of `K'` with the Weil transform of the realization of `K`. The weil-conjectures
   theorem `AlgebraicGeometry.isCurvePerverse_fourierTransform_obj_iff` says that the Weil
   transform preserves perversity for `ψ ≠ 1`. So the perversity of `K'` is not an input.
2. **The local terms of `K`.** The shift `[1]` changes the signs of `r`, `r_z`, `s_z` and
   `a_z`, so `a_z(K) = -a_z(j_!F)`. By `ZeroExtensionLocalTermsStatement`, `a_z(j_!F) = 0`
   for `z ∈ 𝔾_m` and `a_0(j_!F) = r(F) + s_0(F)`. With `FourierLineFinitePointsStatement` (the
   origin has degree `1` and is the only closed point outside `𝔾_m`) this gives
   `Σ_x deg(x) a_x(K) = -r(F) - s_0(F)`.
3. **The monodromy at `∞`.** The punctured trait at `∞` maps to `𝔾_m`
   (`puncturedEndToGm`). By
   `ZeroExtensionPullbackStatement`, the pullback of `𝓗ⁿK` to it is zero for `n ≠ -1`, and
   for `n = -1` it is the pullback of `F`. So `V` is the local monodromy of `F` at `∞`,
   of dimension `r(F)` by `LisseMonodromyRankStatement`, and the monodromy in the other degrees
   is zero. Hence `r_I(K) = -dim V_I` and `s_I(K) = -s(V_I)`, and `V` is the sum of its slope
   summands (`slopesExact`, module `Langlands.Correspondence.Laumon.SlopesProof`).
4. **Case 1, all slopes of `V` below `1`.** A closed point `z ∈ 𝔾_m` lies under some `a₁ ≠ 0`
   in a finite extension `k₁` (`FourierLineFinitePointsStatement`). The slope-one part of
   the monodromy at `∞` over `k₁` has the dimension of `V_1 = 0`
   (`FourierZeroExtensionInfinitySlopeBaseChangeStatement`), so `K'` is lisse at `z` by the first clause of
   `FourierLissityAtFinitePointsStatement`. `PerverseLisseOpenStatement` makes the cohomology
   sheaves of `K'` lisse on `𝔾_m` and zero there outside degree `-1`. Those of `M = K'[-1]`
   are then lisse and zero outside degree `0`. By `FourierLocalRankStatement` (i),
   `r(K') = -r(F) - s_0(F)`, since `V_{]1,∞[} = 0`. By (iii), `r_{0'}(K') = r(K') + r(F) - s_∞(F)`,
   since `V_{[0,1[} = V`. The shift `[-1]` changes the signs:
   `r(M) = r(F) + s_0(F)` and `r_{0'}(M) = s_0(F) + s_∞(F)`.
5. **Case 2, `F` tame at `∞`.** The hypothesis `IsTameLisseAt k ℓ .infinity F` and the
   monodromy `V` are both stated at the end `∞` of `A`. The hypothesis says that
   `endWildInertia k`, the wild inertia of the henselian end field, acts trivially. `V` is a
   representation of the Galois group of the completion `k((1/x))`, acting through
   `completionRestriction k`. By clause 4 of `henselianCompletionRamification` (module
   `Langlands.Correspondence.Laumon.CompletionRamificationProof`), `completionRestriction k`
   maps the wild inertia of `k((1/x))` into `endWildInertia k`. So the wild inertia of
   `k((1/x))` acts trivially on `V`, `V` is purely of slope `0` and `s_∞(F) = 0` (Laumon,
   (2.1.4), p. 154). Case 2 follows from case 1. This needs no input.
6. **Case 4, all slopes of `V` above `1`.** `K'` is lisse at the origin by the second clause of
   `FourierLissityAtFinitePointsStatement`, since `V_{[0,1[} = 0`, and at the other closed
   points as in case 1. The second clause of `PerverseLisseOpenStatement` makes it lisse on
   `A'`. By `FourierLocalRankStatement` (i), with `V_{]1,∞[} = V`,
   `r(K') = -r(F) - s_0(F) + r(F) - s_∞(F)`. So `r(M) = s_0(F) + s_∞(F)`.
7. **Cases 3 and 5, `F` tame at `0`.** `TameZeroSwanStatement` gives `s_0(F) = 0` in cases 1
   and 4.

## Why `LocalTermsStatement` is an input

The Swan term `sheafSwan` of a sheaf is defined with a chosen dense open on which the sheaf is
lisse. Step 2 compares the Swan terms of `𝓗ⁱ(j_!F[1])` and `𝓗ⁱ⁺¹(j_!F)`, which are isomorphic
sheaves. The comparison uses the clause of `LocalTermsStatement` that every dense open on which
the sheaf is lisse gives the same value. `CurvePerverseLissityStatement` (Laumon, Lemme (2.2.1.1))
is not an input. The lissity of `K'` comes from `FourierLissityAtFinitePointsStatement`, and
the passage from lissity at points to lissity on an open from `PerverseLisseOpenStatement`.
