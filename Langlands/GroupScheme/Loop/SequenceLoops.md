# Loop representatives over a product of fields

For an algebraically closed field $K$, let $R=\prod_{i\in\mathbb N}K$.
The maps `sequenceEval K i` are the coordinate projections. For a smooth
affine group scheme $G$ over $K[[t]]$, `SequenceLoopsStatement` asserts
that the map from $G(R((t)))/G(R[[t]])$ to framed disc torsor classes
over $R$ is bijective. It also asserts surjectivity of the evaluation
map from $G(R[[t]])$ to sequences in $G(K[[t]])$.

For any separated target over $K[[t]]$, equality of two maps from
$\operatorname{Spec}R((t))$ can be tested after pullback along every
$\operatorname{Spec}K((t))$ induced by a coordinate projection.

These auxiliary facts support the study of bounded translates in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.4. They arise from
the product description of $R[[t]]$, the field comparison for framed
torsors, and joint injectivity of the projections on Laurent series.
No surjectivity onto arbitrary sequences of Laurent loops is asserted.
