# Ordinary discrete summands from adelic transfer

Arthur, *The Endoscopic Classification of Representations*, §3.2, pp. 134–137, uses auxiliary transfers, extension by zero from a component and the weighted elliptic comparison (3.2.3). `HeckeLinkEvaluationStatement` is a conditional form of this comparison on the projected test space of an ordinary discrete induction diagram. It identifies the proper evaluations in that diagram with the values on adelic transfer tensors used in `HeckeWeightedTransfer`.

Fix a site $i$, a radius $t\geq 0$ and a projected test $x$. In particular one may take the zero extension of a Hecke test on a component. Each proper class $a$ has a transfer setup from the link at $i$ to the next site. `Represents` requires a source tensor $f_a$ to come from a test at one of the link's levels that projects to $x$. The source representative may depend on $a$. A pair consisting of such a representative and an adelic transfer $g_a$ exists for every $a$. For **any** such pairs the proper evaluation is

$$
  A.\mathrm{transferred}(i,a,t)(x)
   = D.\mathrm{residual}(A.\mathrm{next}(i,a),t)(b_a.\mathrm{read}(g_a)).
$$

With the elliptic coefficients of the source setting, these values sum to the proper part. Restoring the residual at the quasisplit principal class gives the sum over all elliptic classes with value the ordinary discrete distribution at $x$. Both sums are `HasSum` statements.

## Hypotheses

* `Conditions` asks for lower nullity on the selected orbital kernels, zero shifts and stability of the residuals on the immediate descendants. `conditions` derives these from ordinary `HeckeDiagram.Inputs` for a nonnegative radius.
* The principal datum must be elliptic and relevant in the quasisplit case and have coefficient one at any self class. In the nonquasisplit case `HeckeDiagram.Comparison` supplies ordinary stabilization on cofinally many projected levels.
* For every proper class there is a target chart $b_a$ satisfying `Compatible` at each of the link's levels. The component index must be the designated one. At points where the ordinary outside unit is nonzero, local evaluation in each retained block must agree with the corresponding coordinate of the ordinary restriction. At each point, the product of the reference values on omitted blocks over every sufficiently large finite set must equal the ordinary outside unit, including its central character. These are explicit coordinate and normalization assumptions.

## Passage to the summands

`finite_product` extends a pure tensor to a large stage and separates its retained factors from the outside product. If the latter vanishes, both extensions vanish. Otherwise `inside` uses the support of the ordinary outside unit in the compact subgroup times the away centre. The compact subgroup has trivial height and the away centre has height in the image of the central subgroup. Hence the retained coordinates belong to the local height domain. `pure_value` then applies the formula for `CentralFibre.extend`. By multilinearity and vanishing on every other component, `projected` and `project_link` identify the two maps on all finite tensors.

`exists_pair` uses the finite matching of `Link.nonempty_matching` and extends by the units. For any specified representation of $x$, `term` first takes a finite transfer on that stage. The ordinary `Diagram.transferred_match` and `project_link` evaluate its inclusion. Uniqueness modulo stable orbital equivalence, followed by chart compatibility with that equivalence and stability on the descendant, allows every other adelic transfer. `sum` uses `Diagram.proper_hasSum`. `full_sum` uses `Diagram.endoscopic_hasSum` and identifies the endoscopic distribution by quasisplit subtraction or by the cofinal ordinary comparison.
