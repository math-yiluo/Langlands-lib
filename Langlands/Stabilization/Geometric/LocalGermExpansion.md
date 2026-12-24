# Germ data at a class from the weighted germ expansions

Sources:

- J. Arthur, *A stable trace formula III. Proof of the main theorems*, §3:
  the expansion (3.3) and the cancellation leading to (3.4), pp. 30–31,
  and Proposition 3.1 and (3.8), pp. 29–33 and 38–39
  (`arthur-stable-trace-formula-III`, SHA-256
  `47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).
- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 1 (2016), II.2.3, pp. 262–263, and II.2.6, pp. 267–268
  (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
  `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

Arthur writes the germ expansions of the two weighted orbital integrals near
a class \(c_v\) of \(M_v\) as scalar sums (3.3),
\[
\sum_{L\in\mathcal L(M)}\ \sum_{\alpha}
\bigl(g^{L,\mathcal E}_M(\gamma_v,\alpha)\,I^{\mathcal E}_L(\alpha,f_v)
 - g^L_M(\gamma_v,\alpha)\,I_L(\alpha,f_v)\bigr),
\]
with \(\alpha\) running over a basis of singular distributions of \(L_v\).
`Langlands.Stabilization.Local.Weighted.WeightedGerm` states the
expansion of Mœglin–Waldspurger in distribution-valued form:
\(I(\gamma)(f)=g(\gamma)(f)+P(\gamma)(f)\), with the top term \(g\)
supported on the classes of \(G\) and the lower terms
\(P=\sum_{L\ne G}J_L\circ h_L\). This module connects the two forms. It
packages the distribution-valued expansions of the ordinary and the
endoscopic weighted integrals, together with the comparisons Arthur uses
on p. 31, into the structure `WeightedGermData`. From these data it proves
(3.4) directly, in a form that does not depend on bases. It also
constructs the scalar `OrdinaryGermData` of
`Langlands.Stabilization.Geometric.LocalCentralCancellation`, with germs
the coordinates in chosen bases of the local duals, and it shows that the
singular difference is the same in both forms.

## Coordinates and filters

- `apply_eq_sum_repr b J w f`: for a basis `b` of a space `W` of
  distributions and a linear map `J`, `J w f` is the sum over `r` of
  `b.repr w r * J (b r) f`. `coe_apply_eq_sum_repr` is the case
  `J = id`. Every scalar expansion below comes from this identity.
- `regularCoord b hh x r`: the `r`-th coordinate in `b` of
  `h (A.eval x)`, the image under `h` of the regular evaluation at `x`
  (`hh` says that `h` takes values in `W`). `regularCoord_congr`: two maps
  that agree at `A.eval x` have the same coordinates.
- `supportedOn_mono`, `eval_mem_supportedOn`: the distributions supported
  on `U` increase with `U`, and `A.eval x` is supported on every `U`
  containing `p x`.
- `tendsto_eval_nearClasses`: the regular evaluations at indices near `C`
  tend to `nearClasses A p C`. `classFilter_le_regularNear` and
  `tendsto_eval_classFilter` give the same at a single class `c ∈ C`. These
  turn an expansion that holds near the classes, in the sense of
  `nearClasses`, into one that holds near the class for the regular
  indices.
- `weightedExpansion_of_locality hW F p hC I P h`: under
  `WeightedGermLaws`, the locality condition `WeightedLocality` gives the
  expansion with the projection representative `weightedProjection`. This
  is how the fields `expansion` and `expansionE` below can be obtained.

## The data

`WeightedGermData hg φ` concerns one class of `M`. Here `A` is the test
space of `M`, `F` the filter of regular indices near the class, and
`hg : IsGerm A F g₀` a representative of the ordinary Shalika germ of `M`.
The fields are as follows.

- `B`, `test`: the test space of \(G\) and the test \(f_v\).
- `Y`, `p`, `C`: the semisimple parameters of \(G\) and the finite set of
  classes over the given class.
- `near`, `tendsto`: a proximity filter on the distributions of `M`, and
  the convergence of the regular evaluations near the class to it
  (for instance `tendsto_eval_classFilter` with `near = nearClasses …`).
- `I`, `IE`: the ordinary and endoscopic weighted integrals, as maps from
  the distributions of `M` to those of \(G\). `regular` says that near the
  class `φ x` equals `IE (A.eval x) test - I (A.eval x) test`.
- `ι`, `T`, `J`, `JE`, `h`, `hE`: the Levi subgroups strictly between \(M\)
  and \(G\), their test spaces, their ordinary and endoscopic weighted
  integrals, and the ordinary and endoscopic germs from \(M\) to them.
- `gE`: the endoscopic germ at \(M\). `topGerm`, `topGermE`: the germs at
  \(G\).
- `expansion`: the expansion of `I` near the classes, with top term
  `topGerm` and lower terms `I ∘ g₀ + properLeviTerms … J h`.
  `expansionE`: the same for `IE`, with `topGermE` and
  `IE ∘ gE + properLeviTerms … JE hE`. The term of \(M\) is the weighted
  integral of \(M\) applied to its germ at \(M\), as in Mœglin–Waldspurger
  II.2.3. Each expansion concerns one weighted integral.
- The comparisons, which are the steps of Arthur's p. 31:
  - `levi_germ` and `proper_germ`: near the class the endoscopic germs at
    \(M\) and at the Levi subgroups strictly between agree with the
    ordinary ones. For \(L\ne G\) this is what Arthur deduces from the
    first local induction hypothesis (1.2).
  - `proper_coeff`: for the Levi subgroups strictly between, the
    endoscopic and ordinary weighted integrals agree at the test on the
    germs of the regular elements near the class. This is what Arthur
    deduces from the second local induction hypothesis (1.3).
  - `top_cancel`: near the class the top terms take the same value at the
    test. Arthur proves this by descent for a noncentral class. For a
    central class he uses the agreement of the germs at the elliptic
    unipotent classes, and the vanishing at the parabolic ones of the
    orbital integrals of a test in \(\mathcal H(G_v,\zeta_v)^0\). `top_cancel_of_central` derives `top_cancel` from these
    two inputs, stated in a basis `bt` of the distributions supported on
    the classes.

## Results

- `WeightedGermData.singular d`: the linear form on the local dual
  `geometricAt A F` that takes `τ` to `d.IE τ d.test - d.I τ d.test`
  (`WeightedGermData.singular_apply`). It is defined without a basis.
- `WeightedGermData.eventuallyEq d`: near the class, `φ x` equals
  `d.singular (germAt hg x)`, that is,
  \(I^{\mathcal E}_M(g_0(\gamma),f)-I_M(g_0(\gamma),f)\). This is (3.4).
  The proof rewrites `φ x` by `regular` and both expansions. The
  comparisons then cancel the lower terms of the Levi subgroups strictly
  between and the top terms. The term of \(M\) remains. No cancellation
  statement is assumed.
- `top_cancel_of_central bt ht htE test ell elliptic parabolic`: if the
  coordinates in `bt` of the two top germs agree near the class at the
  basis vectors in `ell`, and the test vanishes at the other basis
  vectors, then the top terms agree at the test near the class.
- `WeightedGermData.toOrdinary d b₀ bt b hh hcoeff central ell noncentral
  elliptic parabolic : OrdinaryGermData hg φ`. Its inputs are a basis `b₀`
  of the local dual of `M`, a basis `bt` of the distributions of \(G\)
  supported on the classes, and bases `b i` of spaces `W i` containing the
  ranges of the germs `h i`. They also include the agreement `hcoeff` of
  the weighted integrals of the intermediate Levi subgroups at the basis
  vectors, and the noncentral, elliptic and parabolic inputs of
  `OrdinaryGermData`. The Levi subgroups are indexed by
  `Option (Option d.ι)`: `none` is \(G\), `some none` is \(M\), and
  `some (some i)` is the intermediate Levi subgroup `i`. The germ index
  types are `leviGermIndex`, finite by the instance
  `leviGermIndexFintype`. The germs are `regularCoord` in `bt` and the
  `b i`. At \(M\) they are the Shalika coordinates `shalikaCoord b₀ hg`.
  The coefficients are the values at `test` of `bt r`, of `I` and `IE` at
  `b₀ r`, and of `J i` and `JE i` at `b i r`. The rational classes are all
  the basis vectors of `b₀`. The endoscopic germs at the Levi subgroups
  other than \(G\) are taken to be the ordinary ones. Near the class they
  agree with the germs of `gE` and `hE` by `levi_germ` and `proper_germ`.
  The field `expansion` of the result is proved from the two
  distribution-valued expansions by `apply_eq_sum_repr`. The top
  coefficients of the two integrals coincide because the top term is
  evaluated directly at the test.
- `WeightedGermData.toOrdinary_singular`: the scalar singular form
  `OrdinaryGermData.singular` of `toOrdinary` is `d.singular`.
- `centralEpsilon_of_weightedGerms O hZ hS P hloc hht hfin g hg Φ hΦ κ
  data bounded`: Proposition 3.1(a), without its cuspidality assertion,
  together with (3.8), at a place with a central character. The inputs are
  those of `centralEpsilon_of_ordinaryGerms`, except that `data f c` is a
  `WeightedGermData` and the cancellation statement is not a hypothesis.
  On the local dual at a class `c`, the central component of `ε f` takes
  the value `IE τ test - I τ test` at `τ`. The proof is
  `centralEpsilon_construction` with
  `δ c f = (data f c).singular` and `WeightedGermData.eventuallyEq`.

## Laws used and conventions

- The only law of Mœglin–Waldspurger that this module refers to is
  `WeightedGermLaws`, the extraction law for the top term of one weighted
  integral, used in `weightedExpansion_of_locality`. The module does not
  use `GermComparisonLaws`, the comparison of ordinary and endoscopic
  germs. It also does not use `OrdinaryGermCancellationStatement` or any
  identity between `I` and `IE` at the class being treated. Every
  comparison between the ordinary and endoscopic sides is one of the
  fields `levi_germ`, `proper_germ`, `proper_coeff`, `top_cancel` (and
  `hcoeff` and the central inputs of `toOrdinary`). Arthur derives the
  first three from the local induction hypotheses (1.2) and (1.3), which
  concern Levi subgroups \(L\ne G\), and the last by descent or by the
  argument for a central class.
- Mœglin–Waldspurger work with a twisted space \(\widetilde G\) and a
  character \(\omega\). The statements of
  `Langlands.Stabilization.Local.Weighted` are about linear maps between
  duals of abstract test spaces `Tests`, and no twist enters them. The
  case of Arthur, with the tests of \(M_v\) and \(G_v\) and the central
  character \(\zeta_v\) built into the test spaces (as in
  `LocalCentralEpsilon`), is an instance of these statements.
- Measures. As in `WeightedGerm`, the test spaces carry fixed Haar
  measures. Distributions are in the dual coordinates. The scalar germs
  and coefficients depend on the choice of bases of the local duals, that
  is, on the normalization of the singular orbital integrals. Their
  products do not: by `apply_eq_sum_repr`, each inner sum over a basis
  equals the value of the corresponding weighted integral at the germ.
  The singular difference `d.singular` is defined without a basis, and
  `toOrdinary_singular` shows that the scalar form agrees with it for
  every choice of bases.

## Scope

The module does not prove the following inputs.

- The germ expansions `expansion` and `expansionE`. With
  `WeightedGermLaws`, they follow from the locality of each integral,
  which is analytic input.
- The comparisons `levi_germ`, `proper_germ`, `proper_coeff` and
  `top_cancel`, or the inputs of `top_cancel_of_central`.
- The hypotheses of `centralEpsilon_construction` listed in
  `LocalCentralCancellation`.
