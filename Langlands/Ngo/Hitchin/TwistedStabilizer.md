# Evaluation in the stabilizer after twisting

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.3.2, p. 58,
uses the comparison $\chi^*J\to I$ from Lemma 2.2.1 to act by
automorphisms of a Higgs pair. The first step is to evaluate this
comparison on fields twisted by the line bundle. This module constructs
that evaluation, starting with a comparison and compatible scalar actions.

## The evaluation laws

Let $G$ act on $V$ by $b$, let $\chi:V\to C$, and let $J$ be a group
scheme over $C$, all over a scheme $Y$. A `StabilizerEvaluation b χ J`
assigns to each $x\in V(W)$ and $c=\chi(x)$ a homomorphism

$$
J_c(W)\longrightarrow G(W),\qquad j\longmapsto A_x(j).
$$

It is natural on all $Y$-schemes, $A_x(j)$ fixes $x$, and
$A_{gx}(j)=g A_x(j)g^{-1}$ whenever both fields have parameter $c$.
For a section group `fibreGroup b ε`, `ofSection` constructs this data
from `IsEquivariantExtension` for a given comparison homomorphism.
It uses `ActionStabilizer.Scaling.evalHom`, whose evaluation agrees with
`sectionValue`. The scalar compatibility `Compatible` says that scaling
both $x$ and $j$ preserves $A_x(j)$. For multiplicative group actions,
`groupDilation` and `compatible_ofSection` extract the group law on fibres
and the compatibility of evaluation from `IsSectionScaling`.

## Descent

Use a line bundle $D$ on $Y$ and scalar actions $\alpha,\delta,\sigma$
on $V,C,J$ respectively. Assume that $\alpha$ commutes with $b$, that
$\chi$ is equivariant, that `GroupDilation J δ σ` holds and that the
evaluation is compatible. Given representations `B`, `T`, `E` of the
three line twists, `StabilizerEvaluation.twist` gives an evaluation on
$V_D$ for the twisted group over $C_D$. The hypotheses concern the
untwisted objects. No section of the twisted characteristic map is used.

In a frame on a test $U\to W$, `GroupDilation.fiberCoord` computes
the coordinate of $j$ in the appropriate fibre group by a homomorphism.
Composing with the evaluation gives `frameEval`. The scaling law makes
this independent of the frame. Naturality of evaluation and of the charts
then gives compatibility on all refinements.

`LineFrame.existsUnique_descend` uses the sieve of maps whose sources
admit a frame. It contains a Zariski cover, so representable fppf sheaves
glue on this sieve. This gives `twistedEval`, characterized by
`twistedEval_chart`. The group identities, naturality, fixed-point and
conjugation laws follow by checking them on framed tests. This constructs
the comparison on points before passing to a torsor with an equivariant
field map.
