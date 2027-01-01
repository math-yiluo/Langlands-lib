# Finite tests for a p-adic proper packet

This is a consequence of the local models for the endoscopic character
identities and intertwining relations of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3, §§1.6 and 1.10](https://arxiv.org/abs/2410.13504v3).
The simultaneous choice of level and the bounds below are derived here.

## Common cosets and independent overlap bases

Fix a key $x$ and a positive presentation $q$. Write $P$ for the number of
presentations of $x$, $D$ for the order of its full component quotient,
$d$ for the number of good occurrences in the residual parameter of $q$,
$t$ for the number of GL blocks of $q$ and $c$ for the size of its residual
packet support. Keep the operator system and all transfer choices fixed.

`FiniteCriterion` gives a compact open subgroup $L$ inside any prescribed
open subgroup and inside the identity component. For every compact open
$V\le L$ one can choose a set $S$ of at most $PD$ coset representatives.
For any finite enlargement of $S$ the following equivalences hold.

* A `ProperModel` exists exactly when `SectionChecks` holds. This tests
  the kernel defect on the normalized indicator of $V$ for each positive
  presentation and compares its section with the one from $q$ on the
  supported coset tests.
* A `ProperPacket` with the section values of $q$ exists exactly when
  those checks and the simultaneous flip identities on any fixed family
  of overlap bases hold. `FlipBasis.family` provides one such choice.
  `FlipSamples.iff_fixed` follows by passing through `FlipBasis.tests_iff`
  at each representative, so no choice needs to depend on the coset tests.

`FiniteCriterion.of_samples` uses [common section checks](CommonSectionLevel.md)
under semisimplicity, block presentations throughout the table and the
action laws at positive presentations. It takes the two equivalences with
section levels and flip samples as hypotheses. `LocalSystem.proper_finite_checks`
proves these equivalences by `proper_criterion` and [proper_samples](ProperReduction.md).
It derives the action laws from `proper_operators`, using dimension preservation
from the tower strings. It assumes semisimplicity for the extension, the
mixed ordered and reflection results, the pure range, lower component claims
and smaller word packets, reflections, tower strings, proper charts,
`ProperDescent` and both induction trace statements. In particular the
principal reduction, the ordered reductions at padded representatives and
the overlap geometry remain inputs. Selection of the level and spanning
sets can use the full distributions. The result gives no algorithm to
compute them from the parameters.

## Total number of overlap tests

For a representative with `SimpleSides`, each inserted block of $q$ is good.
`SimpleSides.code` stores the Arthur-shifted representative on the residual
positions and on the false position of each pair. The word `pairWord` over
the shifted representative has every flip equal to one by `SimpleSides.flip`.
The true coordinate is therefore determined by the false coordinate. Using
the placement equivalence and cancelling the Arthur shift proves injectivity.
There are at most $2^{d+t}$ such representatives, counting the actual ordered
representatives before passage to the component quotient.

`FlipBasis.total_bound` sums the [individual bounds](ProperSamples.md) to
obtain at most $2^{d+t}(1+c)$ overlap tests. When all these tests hold,
`FlipBasis.total_of_tests` gives the sharper $2^{d+t}c$ by independence of
the sampled residual trace vectors. These bounds count basis indices,
including repetitions across different representatives.
