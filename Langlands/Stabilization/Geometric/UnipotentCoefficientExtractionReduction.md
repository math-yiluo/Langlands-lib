# Coefficient extraction from localization and admissible independence

`Langlands.Stabilization.Geometric.unipotentCoefficientExtraction_of_localization`
derives [`UnipotentCoefficientExtractionStatement`](UnipotentCoefficientExtraction.md)
from [`UnipotentLocalizationStatement`](UnipotentLocalization.md) at the finite
place $q\in S$. The argument follows Arthur, *A stable trace formula
III. Proof of the main theorems*, §9, pp. 129–131, where the coefficient
identities are read off from (9.3) and (9.4) at $V=S$.

## Linear algebra

`indicator_eq_of_finsum_mem_eq` compares two finite expansions
$\sum_{i\in s_1}c_1(i)v_i=\sum_{i\in s_2}c_2(i)v_i$. If both supports lie in
a set $s$ on which the family $v$ is linearly independent, then the extended
coefficient functions $1_{s_1}c_1$ and $1_{s_2}c_2$ agree. Both sums are
rewritten over the union of the two finite supports, and independence is
applied to the difference.

`linearIndependent_prod_of_cut` proves independence of a family $\varphi$
indexed by pairs $(y,a)$ from two properties. A *cut* replaces any test by
one with the same values at the pairs $(z,a)$ and zero values at every pair
$(y,a)$ with $y\ne z$. A *shift* turns the values at $(z,a)$ into the values
$\psi_a$ of an independent family. Given a relation $\sum c_{(y,a)}\varphi_{(y,a)}=0$
and a pair $(z_0,a_0)$, apply it to the cut of a shifted test. What remains
is a relation $\sum_a\bigl(\sum_{x=(z_0,a)}c_x\bigr)\psi_a=0$. Its
coefficient at $a_0$ is $c_{(z_0,a_0)}$, which therefore vanishes.

## The unipotent part

All indices in `D.Γunip` lie over a single part. This is the uniqueness of
the unipotent part (`GlobalCentralTorus.Character.IsUnipotentPart.unique`
together with `DistributionBasis.mem_Γunip_iff_part`). The extended indices
in `D.ΔEunip` lie over the same unique part. This reduces finiteness and
independence to the corresponding properties on one part.

- `DistributionBasis.finite_Γunip_inter_support` and
  `DistributionBasis.finite_ΔEunip_inter_support` show that a finitely supported
  coordinate family has only finitely many nonzero values on these index sets.
- `DistributionBasis.linearIndepOn_Γunip` shows that the evaluations
  $f\mapsto f_G(\alpha)$, $\alpha\in$ `D.Γunip`, are independent on a space of
  tests once the basis of the unipotent part is independent there.
- `DistributionBasis.linearIndepOn_ΔEunip_diff` gives the same conclusion for the
  transferred evaluations on `D.ΔEunip \ D.Δ`, given independence of the
  non-stable indices of the unipotent part.

`UnipotentLocalizationStatement.invariant_independent` applies
[`admissibleUnipotentIndependence`](AdmissibleUnipotentIndependenceProof.md)
using the Weyl cutoffs from localization. The preceding change of indices
gives independence on `T.adm` for the full set `D.Γunip`.
For `UnipotentLocalizationStatement.unstable_independent`, localization
also turns the stable orbital kernel condition into the stable fibre kernel
condition. Together with `D.StableSpan` this gives the corresponding
independence on `T.adm ⊓ D.stablyNull` for `D.ΔEunip \ D.Δ`.

## Central translation

`GlobalCentre.weylTuple_translatePoint` shows that the generalized Weyl
polynomials are unchanged by a central translation. The local images of a
rational central element are central (`GlobalCentre.atComponent_mem_center`),
and `weylPolynomial_mul_central` applies. Translation of the domain is
continuous, so the closed support of a translated test lies in the preimage
of the original closed support under that translation. Hence
`GlobalCentre.translateTest_mem_adm` shows that central translation preserves
`T.adm`. `GlobalCentre.translateTest_translateTest_inv` and
`GlobalCentre.classTranslate_translateTest_inv` undo a translation. Under
`Q.TrivialOnTorusKernel`, `GlobalCentre.classTranslate_one` shows that the
class of the identity acts trivially. `GeometricTests.mem_adm_of_support_subset`
shows that `T.adm` is closed under shrinking the support.

## The empty unramified product

For the empty product the only unramified class is `emptyClass`. It belongs to
each unipotent summation set as soon as one index witnesses membership. Its
orbital factor is $1$, and the product maps fix every index. We use the three
identities `aUnipS_emptyUnit`, `aEndUnipS_emptyUnit` and `bUnipS_emptyUnit`
from [UnipotentComparison](UnipotentComparison.md).
The lemmas `translateUnipotentForm_emptyUnit`,
`translateEndoscopicUnipotentForm_emptyUnit` and
`translateStableUnipotentForm_emptyUnit` rewrite the translated forms as
finite sums of `aEll`, `aEndEll` and `bEll` against the translated
evaluations.

## Assembly

From the localization hypothesis, `UnipotentLocalizationStatement.vanish`
gives for each test a finite set of classes outside which every unipotent
evaluation of the translate vanishes. This proves both finiteness clauses
(`extraction_finite`, `extraction_stable_finite`).
`UnipotentLocalizationStatement.cut` provides, for each class $z$, a test of
smaller support that keeps the unipotent evaluations at $z$ and kills them at
every other class. Under the kernel condition, the cut preserves stable
nullity.

- `extraction_linearIndependent_invariant` applies
  `linearIndependent_prod_of_cut` using the cut and inverse translation.
  The starting family consists of the evaluations on `T.adm` restricted
  to `C.ΓEunip ⊆ D.Γunip`.
- `extraction_elliptic` applies the vanishing sum to the cut at the identity
  class. Only the identity term survives, which gives
  $\sum_{\alpha\in\Gamma^{\mathcal E}_{\mathrm{unip}}}a^{G,\mathcal E}_{\mathrm{ell}}(\alpha)f_G(\alpha)
   =\sum_{\alpha\in\Gamma_{\mathrm{unip}}\cap\Gamma_{\mathrm{ell}}}a^G_{\mathrm{ell}}(\alpha)f_G(\alpha)$
  on `T.adm`. `indicator_eq_of_finsum_mem_eq` compares the coefficients. Off
  `D.ΓellUnip`, the first clause of `C.EllipticInputs` makes $a^G_{\mathrm{ell}}$
  vanish.
- `extraction_linearIndependent_endoscopic` uses the same argument on
  `T.adm ⊓ D.stablyNull`, indexed by
  `C.ΔEunip \ C.Δunip ⊆ D.ΔEunip \ D.Δ` (`CoefficientFamilies.ΔEunip_diff_subset`).
  The translates stay stably null by hypothesis and by `classTranslate_mk`.
- In `extraction_stable_vanish` the cut at the identity class turns the
  vanishing sum into
  $\sum_{\beta\in\Delta^{\mathcal E}_{\mathrm{unip}}}b^G_{\mathrm{ell}}(\beta)f^{\mathcal E}_G(\beta)=0$
  on stably null admissible tests. Stable indices vanish on such tests, so
  only `C.ΔEunip \ D.Δ` contributes. Comparison with the empty expansion
  gives $b^G_{\mathrm{ell}}(\beta)=0$ there. The cut itself preserves stable
  nullity, and the identity class acts trivially by the torus kernel
  condition. Thus this implication requires no assumption on how general
  translations act on `D.stablyNull`.

`unipotentCoefficientExtraction_of_localization` collects these conclusions.
