# Generating the graph of residual descent by matched pairs

This is a linear criterion for the [comparison at the Arthur elements](OriginChart.md).
It uses the character relations and normalizations in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§§1.6 and 1.10, through the formal [parabolic transfer](../ECR/ParabolicDescent.md).

## Generators

Let $x$ be the target of a proper induction, $y$ the residual key and $z$ the
Arthur element of $y$. Use the padded representative of $z$ for $x$. The two
full Schwartz–Bruhat spaces give a product space `TestPair`. A pair $(f,g)$
in `OriginPairs` has the component supports prescribed at these representatives.
It has tensor families of matching transfers on both sides with the same
finite index set. Corresponding tensors satisfy `Factors.Linked`, which uses
principal transfer and the comparison of twisted characters in the positive
and negative factors. The auxiliary general linear test data and the factor
comparisons can be chosen separately for each pair.

For a family of size different from one, the generator requires the two
character relations `TensorRelation` for matching sums at that size,
including size zero. `pure_mem` takes two individual matching tensors with
a link between them and the required supports. The singleton sum reduces to
the tensor itself, with no extra character relation in this construction.

## Passing to the graph

`origin_on_span` assumes ECR2 at the two specified representatives. Regard
the two normalized packet distributions as linear forms on their full test
spaces. Each generator belongs to the kernel of their difference on the
product. Indeed, apply ECR2 to singletons or the given sum relations at other
sizes, then `Factors.value_eq` to each linked pair of tensors. The entire
complex span is in this kernel. The padded representative agrees with the
target Arthur element modulo the central relations by `ProperInduction.shift`.

`OriginChart.Spanned` requires $(f,f_0)$ to lie in this span whenever $f$
is supported on the identity component and $f_0$ is its residual test. An
individual generator need not itself lie in this graph. `Spanned.comparison`
evaluates the kernel identity on the graph. In particular, a span built
entirely from `pure_mem` needs only the ordinary ECR2 inputs in this step.

`MatrixChart.origin` retains the measure, coordinates and component condition
of a matrix chart. `MatrixChart.spanned` uses its `LinkedTests` at $z$ alone.
The padded representative has zero determinant, so $f$ has the required
support, and the component lemma gives the support of $f_0$. Each graph pair
is then already a generator. The existence of the indicated matches or of
spanning families for particular groups remains an input.
