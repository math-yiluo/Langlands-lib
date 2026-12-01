# The inputs of the Grothendieck–Ogg–Shafarevich formula on the affine line

The module `Langlands.Correspondence.Laumon.AffineLineEulerPoincareInputs`, namespace
`Langlands.Henniart.Laumon`, splits `AffineLineEulerPoincareStatement` (module
`Langlands.Correspondence.Laumon.FourierRankComparisons`) into inputs. Two of them are stated in
the module `Langlands.Correspondence.Laumon.EulerPoincare`: the ℓ-adic formula on a proper
smooth curve `AdicEulerPoincareStatement` and the local terms `LocalTermsStatement`. This module
states the two comparisons of Swan conductors that the formula on the affine line needs besides
them, and states that the four inputs imply it. It states propositions and proves nothing, apart
from one instance.

## Setting

`k` is a finite field and `ℓ ≠ char k` a prime. `A = fourierLine k` is the affine line,
`P = fourierDualCompletion k` the projective line `ℙ¹_k` (both in `Over (Spec k)`, module
`FourierRealization`), and `j = fourierDualChart k : A → P` the standard affine chart
`x ↦ [x : 1]`, an open immersion. The definitions of local invariants are those of
`EulerPoincare`, in Laumon's notation:

- the cohomology sheaves `𝓗ⁿK` of a complex (`curveCohomologySheaf`);
- the Swan conductor `sw_z(F)` of an `ℓ`-adic sheaf `F` at a point `z` (`sheafSwan`): if `F`
  is lisse on some nonempty open, the Swan conductor `s(V)` of Laumon (2.1.2.5), p. 152
  (`ladicSwan`), of the local monodromy of `F` at a place of the function field above `z`,
  computed on a chosen nonempty open where `F` is lisse, with a chosen affine neighbourhood,
  place and completion datum; if `F` is lisse on no nonempty open, `0` by definition. Laumon's
  `ℓ`-adic sheaves are constructible (convention (0.5), p. 134), hence lisse on a dense open of a
  curve, so the second case does not occur in the source;
- the local monodromy at `∞` of `𝓗ⁿK` for a complex `K` on `A` (`infinityMonodromy`, module
  `FourierRanks`): the monodromy of the pullback of `𝓗ⁿK` to the punctured henselian trait at
  `∞`, a representation of the absolute Galois group of `k((1/x))` through the bridge
  `completionRestriction k`.

The module adds:

- the instance `fourierDualCompletion_isIntegral`: `P` is integral. It is the instance
  `ProjectiveLine.isIntegral` of weil-conjectures for `ℙ¹` over a field, transported to the
  object `P` of `Over (Spec k)`. `sheafSwan` and `curveCohomologySheaf`-based invariants on `P`
  need it.
- the point `fourierDualInfinity k : P`, the point `∞ = [1 : 0]`: the value at the point of
  `Spec k` of the section `ProjectiveLine.infinity` of weil-conjectures. By
  `ProjectiveLine.compl_opensRange_affineChart_eq_singleton` it is the only point of `P` outside
  the image of `j`.

## The statements

| Declaration | Content | Source |
| --- | --- | --- |
| `OpenImmersionSheafSwanStatement` | for a smooth integral curve `X` over `k`, an open immersion `j : Y → X` of an integral scheme, any `ℓ`-adic sheaf `F` on `X` (not only constructible ones) and a closed point `y` of `Y`: `sw_y(j^*F) = sw_{j(y)}(F)` | Laumon 1987, (2.2.1), p. 155; derived, see below |
| `InfinitySheafSwanStatement` | for a complex `K` on `P` and every `n`: `sw_∞(𝓗ⁿK) = s((𝓗ⁿ j^*K)_{η_∞})`, the Swan conductor at the point `∞` of `P` equals `ladicSwan` of `infinityMonodromy k ℓ (j^*K) n` | Laumon 1987, (2.2.1), p. 155, with (2.1.1), p. 151, and (2.1.2.5), p. 152; derived, see below |
| `AffineLineEulerPoincareReductionStatement` | `AdicEulerPoincareStatement`, `LocalTermsStatement` and the two statements above imply `AffineLineEulerPoincareStatement` | Laumon 1987, Théorème (2.2.1.2), p. 156, applied in the proof of (2.3.1.1), pp. 158–159 |

All three are `Prop`-valued definitions in one universe `u`, the universe of `k`. In
`OpenImmersionSheafSwanStatement`, `X : Over (Spec k)` has `SmoothOfRelativeDimension 1`,
`LocallyOfFiniteType`, `IsSeparated`, `QuasiCompact` and `IsIntegral`, the hypotheses of
`LocalTermsStatement`; `Y` is any integral scheme with an open immersion into `X.left`, and `y`
ranges over `Y.finitePoints`, the points with finite residue field (the closed points). In
`InfinitySheafSwanStatement`, `j^*K` is `(boundedConstructibleUpperStar _ ℓ (fourierDualChart
k)).obj K`.

## Where the two comparisons come from

Laumon (2.2.1) defines the local terms of a constructible complex on a curve at a closed point
from the local monodromy at that point, that is, from the restriction of the cohomology sheaves
to the henselian trait at the point, and remarks there that these integers depend only on the
restriction of the sheaf to that trait and not on the choices of geometric points. In the
Library, `sheafSwan` is computed with choices (a nonempty open where the sheaf is lisse, an
affine neighbourhood, a place of the separable closure of the function field above the point,
and a completion datum at the place), so the two uses of this
locality in the proof of the formula on `A` are separate statements.

- `OpenImmersionSheafSwanStatement`. The statement quantifies over all `ℓ`-adic sheaves `F`
  on `X`, and the two cases of `sheafSwan` occur on both sides together: if `F` is lisse on a
  nonempty open `U` of `X`, then `j^*F` is lisse on the nonempty open `j⁻¹(U)` of `Y` (`X` is
  irreducible and the image of `j` is a nonempty open); if `j^*F` is lisse on a nonempty open `V`
  of `Y`, then `F` is lisse on the open `j(V)` of `X`.
  - If `F` is lisse on some nonempty open, the open immersion `j` identifies the function fields
    of `Y` and `X`, the affine opens of `Y` with affine opens of `X` contained in the image, and
    the places above `y` with those above `j(y)`, and a nonempty open where `F` is lisse
    restricts to a nonempty open of `Y` where `j^*F` is lisse. Both Swan conductors are
    therefore `s(V)` of the same local monodromy at corresponding places. This case extends to
    an open immersion the independence of choices that `LocalTermsStatement` states on a single
    curve, and it is the only case for Laumon's constructible sheaves.
  - Otherwise neither `F` nor `j^*F` is lisse on a nonempty open, and both sides are `0` by the
    definition of `sheafSwan`. This case extends the statement beyond Laumon's convention (0.5)
    to all `ℓ`-adic sheaves on the pro-étale site.
- `InfinitySheafSwanStatement`. At the point `∞` of `P`, `sheafSwan` uses a place of
  `k(x)^sep` above `∞` and a completion datum there. `infinityMonodromy` uses the punctured
  henselian trait at `∞` of `A` (coordinate `1/x`, Laumon (2.1.1), p. 151) and the bridge
  `completionRestriction k` from the absolute Galois group of `k((1/x))`. Both are the local
  monodromy at `∞` of `𝓗ⁿK`, restricted to `A` (the cohomology sheaves of `j^*K` are the
  restrictions of those of `K`), read through two identifications of the decomposition group at
  `∞` with the absolute Galois group of a field of Laurent series over a finite field, and `s(V)`
  does not depend on such an identification.

## The reduction

`AffineLineEulerPoincareReductionStatement` records the computation of Laumon, proof of
(2.3.1.1), pp. 158–159, with the Grothendieck–Ogg–Shafarevich formula (2.2.1.2) on `P`. For a
complex `K` on `A`, let `j_!K` be its extension by zero to `P`:

- `χ_c(A_k̄, K) = χ(P_k̄, j_!K)`, and `AdicEulerPoincareStatement` (second part) gives
  `χ(P_k̄, j_!K) = r(j_!K) χ(P_k̄, ℚ̄_ℓ) - Σ_z deg(z) a_z(j_!K)` over the closed points `z` of `P`;
- `r(j_!K) = r(K)` and `χ(P_k̄, ℚ̄_ℓ) = 2`, the genus of `ℙ¹` being `0`;
- the closed points of `P` are `∞`, of degree `1`, and the images `j(x)` of the closed points `x`
  of `A`, with `deg(j(x)) = deg(x)`; at `j(x)` the stalk ranks of `j_!K` are those of `K`, and by
  `OpenImmersionSheafSwanStatement` its Swan terms are those of `K`, so `a_{j(x)}(j_!K) = a_x(K)`;
- at `∞` the stalk of `j_!K` vanishes, so `a_∞(j_!K) = r(K) + s_∞(j_!K)`, and by
  `InfinitySheafSwanStatement`, `s_∞(j_!K) = Σ_n (-1)ⁿ s((𝓗ⁿK)_{η_∞}) = infinitySwan k ℓ K`,
  as `j^*j_!K ≅ K`;
- `LocalTermsStatement` on `P` makes the sum over the closed points of `P` a finite sum.

Altogether `χ_c(A_k̄, K) = 2 r(K) - Σ_x deg(x) a_x(K) - (r(K) + s_∞(K))`, which is the formula of
`AffineLineEulerPoincareStatement`.
