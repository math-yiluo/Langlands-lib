# One-sided constant terms in ordered transfer

This module applies `ProperPlacement` and `ProperContraction` to the conditional packet criterion of `ProperReduction`. It concerns the ordered relation in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.6 in the setting of parabolic induction of §1.10.

## Tests and support

Suppose that the added pairs of a presentation $p$ at $x$ are together on side $δ$ for the actual sign vector $s$. Let $t$ be the restriction to the retained places and $y$ the residual key. `Together.det` reindexes the determinant sum by the placement equivalence. Each good pair contributes two identical terms, whose sum vanishes in $\mathbb{F}_2$. Thus $s$ and $t$ have equal determinant parity. The same holds for the padding of $t$ by `alignment.det`. This proves `support_pad`, including when the pairs are negative and $s$ differs from the padding. The proof uses no determinant condition on the central element.

An `OrderedStep` from $(x,s)$ to $(y,t)$ has two forms. The positive form carries a `FactorStep` for the positive keys and an identification of the negative keys. The negative form has the opposite assignments. In `send` the two tests retain their order. The changing factor uses its own ordinary chart, evaluated against the inducing GL character, and the other test is transported along the equality of keys. `OrderedStep.value` follows by multiplying `Side.contract_value` and `Side.carry_value` in the specified order. It assumes the ordinary induction trace formula. The assignment of the induced decomposition is part of the factor step, including when the changing factor has the full degree of the source.

## Application to descent

`FactorDescent` requires a positive-length presentation, a source chart $C$, and an ordered step $S$ of the side specified by `Together`. For every supported match $(f,h)$ it requires the residual match

$$
   C_*f \longleftrightarrow_{y,t} S.\mathrm{send}(h).
$$

The source and the changing factor have separate GL models. The hypothesis uses their contracted tests at the fixed embeddings. It does not assume equality of the two endoscopic values. `FactorDescent.ordered` proves `OrderedReduction` by support descent, `OrderedStep.value`, and the single-generator inclusion in `orderedSpan`. The class comparison is `Together.lift`.

`ProperDescent.of_steps` takes the other data of `ProperDescent`, the ordinary trace formula and `FactorDescent` for each representative admitting a one-sided single pair. A padded single-pair presentation can be relabelled by `Padded.together`, so this covers every representative required for the ordered part. The step used for the actual descent may remove several pairs. This criterion leaves the construction of the charts, assigned decompositions and residual matches as inputs. It does not assert that all ordered choices admit such steps.
