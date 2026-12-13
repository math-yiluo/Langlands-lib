# Lowering to the extremal line

`RealSegmentExtremalLoweringStatement` gives the central lowering used in the translation argument of Mœglin–Waldspurger I.7. The coefficient is the exterior translation tensor with a scalar Lie twist through the Levi projection. The parabolic and projection have the paired matrix description, with a grading negated by the involution and strictly decreasing by block. The twist has diagonal values $c$ constant within each block. Let $S,T$ have size $p$, strictly above and strictly below their respective complements in this grading. The distinguished index $v_0$ repeats $(S,T)$ in all $m$ tensor positions.

The hypotheses use four descending strings of lengths $r,s,s,r$ with $r,s>0$, allowing extra positions with prescribed base values and zero weight. In the indexing $E$ the real base values have heads $b+t+m,b'+u+a',b'-u-a',b-t-m$ and the weight of $v_0$ is constant on each string with values $-m,-a',a',m$. The bounds are $0\le u\le t$, $|b-b'|\le t-u$, $a'\in\{0,m\}$ and $mp\le rm+sa'$. `StringReversesBlock` requires each ordered pair of positions on a string to be in reverse order in one block or both in the padding. This condition is used on the first three strings.

At the normalized character of $v_0$, `CoinductionCenterLowers` holds from the whole twisted tensor to `realSegmentExtremalSubspace`. In particular a single central element of character value one works for all the parabolic Lie maps in that predicate.

The proof first shows `realSegmentTranslationHeightLowering` under the condition that equality of characters forces equality of heights for blockwise weakly increasing weights. All heights are integral. Induction on the distance below the desired height composes the operators given by `realSegmentTranslationLayerLowering`. A minimum height exists on the finite nonempty index set and its filtration space is the full module.

Reversing the order on a block turns an increasing weight into an antitone one, and padding has zero weight. Thus `realSegmentTranslationLayerExclusion` supplies the equality of heights. The top space at the height of $v_0$ is the extremal line by `realSegmentTranslationHighestLayer`.
