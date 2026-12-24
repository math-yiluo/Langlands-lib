# From the spectral identity on pairs to twisted stabilization at each radius

`HeckeHypothesisStatement` gives a conditional form of Arthur, *The
endoscopic classification of representations*, §3.2, (3.2.3) and
Hypothesis 3.2.1, pp. 134–137, and Mok, arXiv:1206.0882v5, §4.2,
(4.2.1) and Hypothesis 4.2.1, pp. 88–90. The spectral input is the
equality at individual pairs of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, X.8.1 (2), p. 1241, expressed
as `B.SpectralIdentity d`. The three [models of the dual centre](HeckeWeight.md)
cover the split twisted general linear, quadratic restriction of scalars
and even orthogonal calculations.

## Identification on a test

The same model `M` supplies the origin, the proper Levi terms and the
unshifted traces. The hypothesis on the split centre makes its fixed
height space trivial by [HeckeOrigin](HeckeOrigin.md). In this case
`atHeight_value` proves that evaluation at height zero equals evaluation
at frequency zero, by the zero-height integral formula and the unit mass
of the trivial frequency space.

Write $\phi$ for the adelic test with the same underlying function as the
Hecke test $f$. The statement supplies an equivalence of test spaces with
this property. In `radius_on_display`, intersect the cofinal set of
displays of the nonzero spectral parts with the eventual level and unit
conditions on $f$. Apply the [pair sum](HeckePairSum.md) at that one level
for all $t\geq 0$. This proves the equality of $I_t(f)$ with `piece S N d t φ`
under the indicated trace formula and summation inputs.

`Evaluation` also gives a formula at **every** $V$ containing the ramified
set for which $\phi$ has outside units. The discrete decomposition gives
an individual match at each active datum. `exists_match` chooses these
together. For every matching family $g$, the zero-height coefficient at
$(\nu,c)$ is `B.pairTrace g ν c`. For each $t\geq 0$ we have

$$
 I_t(f)
 =\sum_{\|\operatorname{Im}\nu\|=t}\ \sum_c M(\nu,c,\phi,0)
 =\sum_{\|\operatorname{Im}\nu\|=t}\ \sum_c B(g,\nu,c).
$$

Here $M$ denotes `M.value` at $V$ and $B$ denotes `B.pairTrace`.
`evaluation_of_radius` proves these two iterated sums using
[regrouping](HeckeRegroup.md), the realization of each spectral part
and the pair trace identity. It also proves the sum over nonnegative
radii with value `S.trace d φ`. The statement identifies this distribution
with `B.distribution`, and gives `B.TraceIdentity M` on the unit and
spherical test classes of X.5.9.

## Inputs and scope

* The twisted trace formula supplies `M.Realizes`, `AtLevels` on the
  selected operators of `M`, and the finite level Hecke decompositions
  `ExpandsAt`. The latter include the uniform bounds on each Hecke type.
  `C` identifies the test spaces and levels, including the trivial
  central subgroup. Inversion on the canonical split centre is explicit.
* The endoscopic family is exhaustive by `P.full`. Its spectral inputs
  and the compatibility of the imaginary norms are `B.Inputs` and
  `PreservesSize`. The [ordinary diagram](HeckeOrdinarySum.md) has its
  own inputs. The Hecke transfer system is assumed admissible.
* The [orbital charts](HeckeCoverage.md) include ordinary alignment on
  the sources. The Artin product input and these charts give transfer
  compatibility using Whittaker normalization. `Laws` groups the general
  coefficient, transfer, summation, spectral and ordinary comparison
  statements used in this reduction.

The conclusion includes `P.Transfers`, equality of all the endoscopic
weights, [the twisted identity](HeckeTwisted.md) on every Hecke test at
each nonnegative radius and `P.system.Stabilizes I R P.forms`. The last
conclusion supplies the input for [specialization to parameters](HeckeCorollary.md).
The file proves the auxiliary comparisons above and states the combined
implication. It does not construct the model or establish the MW spectral
identity.
