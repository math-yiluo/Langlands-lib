# Affine dimension over a point

For a commutative group scheme \(P\) over \(S\), the predicate
`Langlands.AbelianScheme.HasAffineDimensionAt P s δ` means that a
relative identity component \(H\hookrightarrow P\) has affine dimension
\(\delta\) on the geometric fibre over \(s\). The geometric point is the
spectrum of the chosen algebraic closure of \(\kappa(s)\). The component
is an open subgroup representing `GroupScheme.InRelativeIdentityComponent`
on all test schemes. In the geometric fibre, `HasAffineDimension` measures
the smooth relative dimension of the connected affine kernel in a
geometric Chevalley quotient.

`AffineDimensionAtStatement` assumes that the structural morphism of \(P\)
is smooth of relative dimension \(d\). It asserts the following.

* Each \(s\) has a unique affine dimension, and this number is at most \(d\).
* The same predicate results from computing on any supplied relative
  identity component.
* For every map \(b:T\to S\) and \(t\in T\), the affine dimension at \(t\)
  of the pulled-back group equals that at \(b(t)\) of the original group.

This formulates the well-definedness of \(\delta_s=\dim R_s\) in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§7.1.4–5, printed
pp. 111–112, by working directly over geometric points. The bound comes
from the dimension formula for the Chevalley quotient. Base change follows
by comparing the relative identity components and extending scalars between
the algebraic closures of the residue fields. These assertions leave the
constructibility and semicontinuity of the function separate.
