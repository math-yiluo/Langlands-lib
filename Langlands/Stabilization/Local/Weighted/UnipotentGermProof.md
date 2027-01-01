# Stable and endoscopic weighted Shalika germs at one

`unipotentGermLaws` proves `UnipotentGermLaws`. It implements the forward
implications of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.2.8–9, pp. 271–273, used for stability in III.1.3,
p. 318, and comparison in III.1.5, p. 320. The theorem assumes the
expansions, regular and unipotent integral assertions and indicated
induction hypotheses. It compares the supplied representatives on
`equisingularSupport L` near one. The stable assertion uses the stable
part of this domain and assumes `EquisingularSaturation`. The comparison
does not address extensions of the representatives outside this domain.

## Support and stable localization

The lemma `input` rewrites the semisimple set $\{1\}$ as the fibre of
the Levi centre `D`. By `GermCentre.distributions_eq`, distributions
over that fibre form the annihilator of the tests vanishing locally
at the regular filter. The neighborhood filter of a singleton is the
neighborhood filter of its point. Intersecting with the stable dual
therefore gives exactly `D.param.inputs R D.c`.

For localization, collect the values of the stable parameter whose fibres
are equisingular stable classes. The distributions supported over a finite
subset of these values form a submodule, since addition takes the union of
the two finite sets. Saturation places the source over each equisingular
rational class in this submodule. The identification of this support uses
the Jordan parameter and monotonicity of support on the underlying tests.
Now take a stable element of the sum. Separate one value of its finite
support from the others by a clopen set. The projection and the difference
from the projection are stable geometric by `stableLocalizationLaws`.
On underlying tests the cut is multiplication by the indicator function,
so the two pieces are supported at that value and over the remaining
values, respectively. Induction on the finite set (`split`) proves the
inclusion in the sum of the stable fibres indexed by the chosen values.
This restriction of the index set lets `decompose` retain equisingularity
in every summand.

## The three contributions to an expansion

Write $p$ for `D.ordinary`. For each fixed test $f$, the expansion gives,
for sufficiently near $x$ in its domain,

$$
 I(x)(f) = g(x)(f) +
 \left(I(p x) + \sum_i I_i(g_i(x))\right)(f).
$$

Here $g$ is the top germ and $I_i$ acts on values of the lower germ
$g_i$ in an intermediate Levi. `sourceStabilityLaws` converts the
measured assertions to statements on these linear maps.

* **Nearby input.** Apply `equisingularComparisonLaws` to the regular
  assertions and equisingular expansions class by class. For `nearby`,
  the kernel of the difference of the two integrals contains each
  rational summand, hence their sum. For `nearby_stable`, the inverse
  image of the stable dual contains each stable summand furnished by
  `decompose`.
* **Ordinary projection.** `GermCentre.ordinary_mem` places $p x$ over
  one, where the unipotent comparison applies. On stable inputs,
  `eventually_stable_germ` gives stability of $p x$ near one using the
  finite-dimensional local test quotient of `D`. The identification
  `input` now permits use of the given stability assertion at one.
* **Intermediate terms.** `compare_term` and `stable_term` apply induction
  on the prior triplet to the lower germs. `GermCentre.near_mono`
  restricts the conclusion to the original domain. Since each
  intermediate centre has fibre $\{1\}$, the hypothesis for the larger
  Levi applies to these unipotent values. In `stable_term`, `compatible`
  identifies the stable rows at the intermediate Levi and `ambient`
  identifies them at the target. The finite intersection of the
  resulting neighborhoods works for the whole sum.

## Recovering the top germ

Comparing the two expansions on $f$ leaves $g^E(x)(f)=g(x)(f)$ by
cancellation. For stability, take $f$ in the stable kernel. The input
integral, ordinary contribution and intermediate sum vanish on $f$,
forcing $g(x)(f)=0$.

The range clause of each expansion gives support over the ambient
centre `U` by `GermCentre.Expansion.mem`. Its fibre is $\{1\}$, so
these are unipotent distributions. By `U.distributions_eq` they factor
through the finite-dimensional local test quotient. In the comparison
case `eventually_eq_of_geometricAt` tests lifts of a basis of that
quotient. For stability `eventually_kills_subspace` uses lifts in the
stable kernel of a basis of its image in the quotient. In each case
finitely many tests suffice, giving one neighborhood for the conclusion
as distributions.
