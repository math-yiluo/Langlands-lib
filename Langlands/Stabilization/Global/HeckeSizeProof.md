# Proof of taking a radius in the endoscopic trace identity

`heckeSize` proves [HeckeSizeStatement](HeckeSize.md), the fixed-radius form of
the comparison of Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.5.7–8 and X.8.1 (2), in the grouping of Arthur, *The
endoscopic classification of representations*, §3.2, (3.2.3). The implemented
proof is a formal deduction from the hypotheses of the statement and does not
follow a printed argument.

The hypotheses used are `HeckeRegroupStatement` at the universes of the target
spectrum and at those of the sources, `AdelicLevelSumStatement` at the universe
of the index type `B.J`, `AdelicTransferRealizationStatement`, and from
`AdelicDiscreteDecompositionStatement` only its identity
`S.part B.coefficients V ν c = B.atPair V ν c`. The two copies of
`AdelicUnitSumStatement` and of `AdelicLevelSumStatement` at universe `0` are
used only as the arguments that `HeckeRegroupStatement` requires.

Fix $B$, $N$ with `B.Inputs N` and `PreservesSize B N`, a level $V\supseteq$
`ram`, a test $f$ with `IsUnitOff K.L V f.val`, a family $g$ with
`Matching B V f g`, and a radius $t$.

## Transfer of each source

For each index $j$ write $P$ = `B.source j`, a datum over `S.atRam (B.r j)`,
whose lower bound on places is `ram ∪ B.r j`. The field `B.Inputs.each j`
supplies the four hypotheses of `AdelicTransferRealizationStatement` for the
tests `P.tests`, the rows `P.rows`, the norms `P.norms` and `N`, and the
coefficients `P.stable`: `induction`, `bounds`, `coherent` and `comparison`.
The conclusion gives that `P.rows.total` is semi-finite on `S.atRam (B.r j)`
and, at every level $V'\supseteq$ `ram ∪ B.r j` and matching tests $f'$, $g'$,
$$
  \operatorname{traceAt}(P.\mathrm{rows.total},\nu,f') =
  \sum_{\nu'\in \mathrm{dest}^{-1}(\nu)} \operatorname{traceAt}(P.\mathrm{stable},\nu',g').
$$
The traces on `S.atRam (B.r j)` are by definition those on $S$, since that
spectrum has the same representations and infinitesimal characters.

## The first assertion

Let $j\in$ `B.E V`. By the field `B.level`, `B.r j ⊆ V`, so
`ram ∪ B.r j ⊆ V`, and `Matching B V f g` gives `P.tests.IsMatch V f (g j)`.
Write $h(\nu')$ for `P.spectrum.traceAt P.stable ν' (g j)`.

- *Support.* If $h(\nu')\neq0$, some term of the sum defining `traceAt` is
  nonzero, so some $i$ has `P.stable i ≠ 0` and infinitesimal character
  $\nu'$ (otherwise the indicator `infinitesimalPart` kills every term).
  `PreservesSize B N` at $j$ then gives
  `N.imaginarySize (P.rows.dest ν') = P.norms.imaginarySize ν'`.
- *Convergence.* `HeckeRegroupStatement` for `P.spectrum`, `P.norms` and
  `P.stable` (semi-finite by the first component of `induction`) gives the
  absolute summability of $h$ on `Shell P.norms t`. So $h$ has sum
  `value B j t (g j)` on this shell, and its indicator on
  $s=\{\nu'\mid$ `P.norms.imaginarySize ν'` $=t\}$ has the same sum on all
  infinitesimal characters (`hasSum_subtype_iff_indicator`).
- *Fibres.* By `HasSum.tsum_fiberwise` along `P.rows.dest`, the sums
  $G(\nu)=\sum_{\nu'\in\mathrm{dest}^{-1}(\nu)} (\mathbf 1_s h)(\nu')$ have sum
  `value B j t (g j)`. If $G(\nu)\neq0$, some $\nu'$ in the fibre has
  $\nu'\in s$ and $h(\nu')\neq0$, so by the support step
  `N.imaginarySize ν` $=$ `P.norms.imaginarySize ν'` $=t$. Hence $G$ vanishes
  off `Shell N t`, and its restriction to `Shell N t` has the same sum
  (`hasSum_subtype_iff_of_support_subset`).
- *Comparison.* For $\nu$ in `Shell N t`, the fibre of $\nu$ meets no
  $\nu'\notin s$ with $h(\nu')\neq0$, again by the support step. So
  $G(\nu)$ is the full fibre sum, which is `S.traceAt P.rows.total ν f` by the
  transfer identity at the level $V$.

Thus `piece S N P.rows.total t f`, the sum of these traces over `Shell N t`,
equals `value B j t (g j)`.

## The second assertion

Apply `AdelicLevelSumStatement` to $S$, $N$, the sets `B.r`, `B.E`, the
weights `B.weight` and the rows `fun j => (B.source j).rows.total`. Its
hypotheses are the semi-finiteness on `S.atRam (B.r j)` from the transfer
step, `B.level`, and the fields `support` and `archimedean` of `B.Inputs`.
It gives that every row and their weighted sum `B.coefficients` are
semi-finite on $S$, and at the level $V$ and the test $f$
$$
  \operatorname{traceAt}(B.\mathrm{coefficients},\nu,f)
   = \sum_{j\in B.E(V)} B.\mathrm{weight}(j)\,
     \operatorname{traceAt}(P_j.\mathrm{rows.total},\nu,f).
$$
Sum over `Shell N t`. Each row is absolutely summable on the shell by
`HeckeRegroupStatement` for $S$, so the finite sum and the weights pass outside
the series (`Summable.tsum_finsetSum`, `tsum_mul_left`). The result is
$\sum_{j\in B.E(V)} B.\mathrm{weight}(j)\cdot$ `piece S N P_j.rows.total t f`,
which is `endoscopic B V t g` by the first assertion.

## Semi-finite families

Let $d$ be semi-finite on $S$.

- Under `AtPairs B d V`, every part `S.part d V ν c` equals `B.atPair V ν c`,
  which equals `S.part B.coefficients V ν c` by
  `AdelicDiscreteDecompositionStatement`. The pair clause of
  `HeckeRegroupStatement`, applied once to $d$ and once to `B.coefficients`,
  writes each piece as the sum over `Shell N t` of
  $\sum_c$ `S.trace (S.part · V ν c) f`. These two functions of $\nu$ are
  equal, so the pieces are equal by uniqueness of sums, and the second
  assertion identifies the common value with `endoscopic B V t g`.
- `B.stableCoefficients A d` is by definition `d - B.coefficients`. The
  subtraction clause of `HeckeRegroupStatement` for the semi-finite families
  $d$ and `B.coefficients` gives
  `piece S N (d - B.coefficients) t f = piece S N d t f - piece S N B.coefficients t f`,
  and the second assertion rewrites the last term.
