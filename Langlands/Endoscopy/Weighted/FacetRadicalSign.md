# The radical determinant of a chamber parabolic and the sign of chamber heights

Module `Langlands.Endoscopy.Weighted.FacetRadicalSign`.

Fix inherited data `Y` (`Facet.Inherited`) and a rational parabolic `P_a = Y.parabolics.chart a`
with Levi `M`, for `a : Fin (Y.parabolics.n + 1)`. This module proves the sign inequality behind
the positivity of the negative chamber heights of `FaceChamberStatement`
(`Langlands.Endoscopy.Weighted.FacetWeightSplitReduction`). Let `δ_a` be the character of `M` by
which it acts on the top exterior power of the Lie algebra of the unipotent radical `N_a` of
`P_a` (its value is `|δ_a(m)| = δ_{P_a}(m)`, the modulus character). For every other chamber
parabolic `P_b` and every point `g`, `⟨H_{P_a}(g) − H_{P_b}(g), δ_a⟩ ≤ 0`.

The mathematics is the inequality on the Iwasawa components of unipotent elements: for
`n ∈ N_b(F)` with Iwasawa decomposition `n = u · m · k` relative to `P_a`, the modulus
`δ_{P_a}(m)` is at most `1`. It underlies the positivity of the orthogonal set `{−H_P(x)}`
(Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §17). The Library
statement used here is
`Langlands.GroupScheme.Dynamic.iwasawaDeterminantSign`, whose integrality hypothesis is
`Inherited.adjointIntegralPosition` of `Langlands.Endoscopy.Weighted.FacetAdjointLattice`. The
proofs follow those for `LocalLevi` in `Langlands.Endoscopy.Weighted.LocalParabolicFactor` and
`Langlands.Endoscopy.Weighted.LocalRadicalCharacter`.

## Chamber cocharacters (namespace `Facet.Inherited`)

- `chamberCocharacter Y a` (definition): a cocharacter of `Y.C.G` chosen by
  `Chart.Restricts.exists_cocharacter` for `Y.levi` and `P_a`
  (`Langlands.Endoscopy.Weighted.FacetChamberDictionary`). It satisfies
  `chamberCocharacter_inApartment` (it lies in the apartment of `Y.C` with the pairing
  `Y.levi.pairing P_a`), `parabolic_chamberCocharacter` (its dynamic parabolic is represented
  by `P_a.p`) and `centralizer_chamberCocharacter` (its dynamic centralizer is the range of
  `Y.i`). `isRepresentedBy_centralizer` records that `Y.i` represents the centralizer, since
  `Y.i` is a closed immersion (`Y.levi.closed`).
- `radical Y a` (abbreviation): the rational points of the dynamic unipotent subgroup of the
  chamber cocharacter.
- `exists_factor Y a b`: the chamber cocharacter of `b` factors through `P_a.P`. Its image lies
  in its own centralizer (`Dynamic.range_le_centralizer`), which is `M`, the centralizer of the
  chamber cocharacter of `a`, and this lies in the dynamic parabolic of `a`. The factorization
  is `SubgroupFunctor.IsRepresentedBy.liftOfLE`.
- `chart_factor Y a g`: `g = Y.i(m) · n · k` with `m ∈ M(F)`, `n ∈ radical Y a` and `k` an
  integral point of `Y.base.model`. Write `g = P_a.p(p) · k` by the covering of `P_a`, then
  split `P_a.p(p)` into its centralizer and unipotent parts
  (`Dynamic.exists_centralizer_mul_unipotent`).
- `height_radical_mul`, `height_radical`: left multiplication by the radical does not change
  the height of `P_a`, by `LocalParabolic.height_unipotent_mul` for the factorization of
  `exists_factor Y a a`; in particular the height of `P_a` vanishes on its radical.
- `exists_height_sub Y a b g`: there is `n ∈ radical Y b` with
  `P_a.height g − P_b.height g = P_a.height n`. Write `g = Y.i(m) · n · k` by `chart_factor`
  for `b`. The integral point does not change either height
  (`LocalParabolic.height_mul_of_mem_integralPoints`), the Levi point adds the same
  `valuationHeight` of `m` to both (`LocalParabolic.height_mul`), and the height of `P_b`
  vanishes on `n`.

## The radical determinant (namespace `Facet.Inherited.RadicalModel`)

- `RadicalModel Y a` (structure): a group scheme `U` of finite type with an affine structure
  map and a morphism `iU : U ⟶ Y.C.G` representing the dynamic unipotent subgroup of the chamber
  cocharacter. `nonempty_radicalModel` gives one by `dynamicBaseRepresentability`.
- `det Z` (definition): the determinant character of `M` on the Lie algebra of `U`,
  `(Dynamic.centralizerAdjointAction _ Z.rep).determinantCharacter (Lie.finiteCoordinates Z.U)`.
- `height_nonpos Z b hn`: for `n ∈ radical Y b`, `P_a.height n (det Z) ≤ 0`. Write
  `n = z · u · k` with `z = Y.i(m)` by `chart_factor` for `a`, so that
  `n = (z u z⁻¹) · z · k` with `z u z⁻¹` in the radical of `P_a`
  (`Dynamic.conj_mem_unipotent`). `Dynamic.iwasawaDeterminantSign` applies to the chamber
  cocharacter of `a`, the factorization of the chamber cocharacter of `b` through `P_a`
  (`exists_factor`) and the integral points of `Y.base.model`, which are in integral adjoint
  position with the chamber cocharacter of `b` (`Inherited.adjointIntegralPosition`). It gives
  `|det Z (m)| ≤ 1` for the normalized absolute value. The height of `P_a` at `n` is the
  valuation height of `m` (the steps of `exists_height_sub`), and `localHeightWeight` with
  `exp_localHeight` converts the inequality of absolute values into the inequality of heights.
- `form Z` (definition): the linear form `x ↦ e x (restriction of det Z)` on the central flat
  `t.inside e S`, where the restriction is `LeviHeight.restrict Y.M.p Y.M.L (det Z) ∈ D.X`.
- `form_coord Z H`: `form Z (Y.coord H) = H (det Z)`. This holds because `Y.coord H` is the
  inverse of the evaluation `Y.M.eval t e` (`Chart.eval`) at `H`.
- `form_height_sub_nonpos Z b g`: the form of `det Z` is nonpositive at
  `Y.coord (P_a.height g) − Y.coord (P_b.height g)`. This follows from `exists_height_sub`,
  `form_coord` and `height_nonpos`.

This module does not compute the form `form Z` in terms of roots. It also does not compare the
forms of adjacent chambers.
