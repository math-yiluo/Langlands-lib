# Length-additive composition of Borel intertwining integrals on a central cover

Module `Langlands.Covering.GenuineBorelIntertwiningComposition`, namespace
`Langlands.Covering.GenuineAutomorphic`.

The Borel intertwining integral `borelIntertwiningIntegral U μ w f g` of
`GenuineBorelConstantTerm.lean` integrates `Y ↦ f(s(P_w)⁻¹ ñ(Y) g)` over the coordinates `Y` of
`N_w = N ∩ P_w N⁻ P_w⁻¹`. These are the positions `(i, j)` with `i < j` and `w⁻¹ j < w⁻¹ i`, so
`N_w` is the minus pattern `weylMinusPattern w⁻¹`. This module proves the composition law
`I_{w₁w₂} = I_{w₁} ∘ I_{w₂}` for `ℓ(w₁w₂) = ℓ(w₁) + ℓ(w₂)`, pointwise where the integrand of
`I_{w₁w₂}` is integrable. With it, the intertwining integral of any Weyl element reduces to
those of simple reflections along a reduced word.

## Setting

- `p : E →* GL_r(𝔸_K)` has central kernel killed by a positive integer `n`, and
  `s : GL_r(K) →* E` lifts the rational embedding (a `UnipotentLiftFamily p s` is given).
- `l` is a homomorphic lift of the adelic upper unitriangular group that is compatible with the
  block lifts of `U` (`IsCompatibleBorelLift U l`). The canonical splitting
  `borelUnipotentSplitting` is one (`isCompatibleBorelLift_splitting`).
- `μ` is a σ-finite, translation-invariant measure on `𝔸_K` with the Borel σ-algebra. An additive
  Haar measure is one.
- The length is the inversion count `permutationInversionCount`.

## Definitions

- `weylConjugatePattern w₁ w₂`: the positions `(a, b)` with `a < b`, `w₁⁻¹ a < w₁⁻¹ b` and
  `w₂⁻¹ (w₁⁻¹ b) < w₂⁻¹ (w₁⁻¹ a)`. These are the positions of `P_{w₁} N_{w₂} P_{w₁}⁻¹` that lie
  above the diagonal. `weylConjugateTransitive` shows that the pattern is transitive.
- `weylConjugateEntryEquiv hlen`: the bijection `(a, b) ↦ (w₁⁻¹ a, w₁⁻¹ b)` from the positions of
  the conjugate pattern onto those of `N_{w₂}`. Its inverse needs length additivity.
- `weylMinusToPlus hlen`: under length additivity, the inclusion of `N_{w₂}` in the subgroup
  `WeylPlus R w₁` of upper unitriangular matrices whose conjugate by `P_{w₁}` is again upper
  unitriangular.

## Results

- `weylMinusPattern_mul_iff`: if `ℓ(w₁w₂) = ℓ(w₁) + ℓ(w₂)`, a position belongs to `N_{w₁w₂}` iff
  it belongs to the conjugate pattern or to `N_{w₁}`. This restates `isInversionRoot_mul_iff`.
- `weylConjugatePattern_disjoint`: the conjugate pattern and `N_{w₁}` are disjoint.
- `weylPlusPattern_of_weylMinusPattern`: under length additivity, `w₁` keeps the order of every
  position of `N_{w₂}` (`lt_of_isInversionRoot_of_add`).
- `weylPlusConjugate_weylMinusToPlus`: conjugating by `P_{w₁}` the element of `N_{w₂}` with
  coordinates `X ∘ e⁻¹`, where `e = weylConjugateEntryEquiv hlen`, gives the element of the
  conjugate pattern with coordinates `X`. The proof compares entries with
  `permutation_conjugate_entry`.
- `integral_pi_comp_equiv`, `integrable_pi_comp_equiv_iff`: for the product of copies of a
  σ-finite measure, the integral and integrability are unchanged when the coordinates are
  reindexed by an equivalence.
- `IsCompatibleBorelLift.proj_apply`: a lift compatible with the block lifts of `U` projects to
  the identity, `p (l x) = x`. The proof writes `x` as the decreasing product of its column
  matrices (`borelColumn_product`), and each column is a block lift of `U`.
- `borelIntertwiningIntegral_eq_pattern`: `I_w f (g)` is the integral of
  `X ↦ f(s(P_w)⁻¹ l(n(X)) g)` over the coordinates `X` of the minus pattern of `w⁻¹`, where
  `n(X)` is the pattern element with these entries.
- `borelIntertwiningIntegral_mul_of_add`: under the hypotheses of the setting, if
  `ℓ(w₁w₂) = ℓ(w₁) + ℓ(w₂)` and the integrand `borelIntertwiningIntegrand U (w₁ * w₂) f g` is
  integrable for the product measure, then
  `borelIntertwiningIntegral U μ (w₁ * w₂) f g =
  borelIntertwiningIntegral U μ w₁ (borelIntertwiningIntegral U μ w₂ f) g`.
  The inner integral is Bochner's integral at every point, and so is the outer one.

## Proof of the composition law

1. Rewrite both sides with `borelIntertwiningIntegral_eq_pattern`, so that the integrands use
   `l` on the pattern coordinates.
2. By `weylMinusPattern_mul_iff` and `weylConjugatePattern_disjoint`, the positions of
   `N_{w₁w₂}` are the disjoint union of the conjugate pattern and `N_{w₁}`. The general product
   theorem `measurePreserving_unitriangularPatternProduct` shows that
   `(X_q, X₁) ↦ coordinates of n_q(X_q) n₁(X₁)` carries the product measure to the entry measure
   of `N_{w₁w₂}`. Integrability transfers along this map, and the integral becomes an integral
   over the product.
3. Fubini's theorem (`integral_prod_symm`) gives the iterated integral, outer over `X₁` and
   inner over `X_q`.
4. For fixed `X₁`, reindex the inner coordinates by `weylConjugateEntryEquiv` and use
   `borelLift_weylPlus_conjugate`. The lift of a conjugate is the conjugate of the lift,
   `s(P_{w₁}) l(n₂) s(P_{w₁})⁻¹ = l(P_{w₁} n₂ P_{w₁}⁻¹)`, because the kernel of `p` is central of
   finite exponent. With `P_{w₁w₂} = P_{w₁} P_{w₂}` (`permGL_eq_permutation` and multiplicativity
   of `permutation`), this gives
   `s(P_{w₂})⁻¹ l(n₂) s(P_{w₁})⁻¹ l(n₁) g = s(P_{w₁w₂})⁻¹ l(P_{w₁} n₂ P_{w₁}⁻¹) l(n₁) g`.
   The inner integral is therefore `I_{w₂} f (s(P_{w₁})⁻¹ l(n₁) g)`.

## Relation to the source

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), Proposition I.2.3 (a),
printed pp. 62–63, state the composition law for the local intertwining operators. Their
hypothesis is that `I_{w₁}` and `I_{w₂}` are defined by everywhere absolutely convergent
integrals, and they conclude that `I_{w₁w₂}` is defined and equals `I_{w₁} I_{w₂}`. They prove it
by Fubini's theorem and use it to reduce to simple reflections by induction on the length
(printed p. 63). The intertwining integrals over `N_w(𝔸)` are those of Proposition II.1.2
(printed p. 110). This module proves the adelic composition law on the cover. Its hypothesis is
integrability of the integrand of `I_{w₁w₂}` at the given point, which is what Fubini's theorem
uses. It does not derive this integrability from the convergence of `I_{w₁}` and `I_{w₂}`.

[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
