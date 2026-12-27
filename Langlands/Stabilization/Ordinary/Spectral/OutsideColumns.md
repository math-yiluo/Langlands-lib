# Outside labels in a proper Levi column

Arthur, *A stable trace formula I*, §10, pp. 144–146, uses the
extension identity of §8, pp. 111–112, (8.10)–(8.11), in the proof
of Proposition 10.7. This module derives the identification of
weights used by `ColumnRestriction` from a discrete column identity
of the form of §7, p. 99, (7.9), the extension identity and explicit
indexing hypotheses. The calculation is pointwise in the proper Levi,
relative twist and target discrete class.

## The two orders of summation

Fix a target inducing label $a$. `Branches` expands the stable weight
for each datum $j$ and discrete label $i$ as a convergent sum over
outside labels $c'$. With datum weight $q_j$ and discrete transfer
factor $D_j(i,a)$, the array to be summed is
$$
 q_j b_j(i,c')s_j(c')D_j(i,a).
$$
The twist is fixed in this notation. `transferred` uses joint
summability to evaluate the array as the finite weighted sum of the
Levi columns `onLevi`. It first sums over $c'$, then $i$, then $j$.

`Extensions` indexes the same terms by an inducing datum with a
local and outside pair $x$ and a member $e$ of its finite set of
extensions. The index map must be injective and all omitted terms
must vanish. It requires constancy of the discrete coefficient $b_x$
and transfer factor $D_x$ over the extensions and the factorization
$q_j=q_x q_{x,e}$. Write $c(x)$ for the image outside label.
`Identities` assumes
$$
 r(c(x))=\sum_e q_{x,e}s_{x,e},
 \qquad
 a_{\rm disc}(c)=\sum_{x:\,c(x)=c} q_x b_x D_x .
$$
Here the second sum is required to converge and its left side is
the coefficient of the given target pair in `Outside`.

The finite extension sum at $x$ is therefore
$q_x b_x D_x r(c(x))$. Regrouping by $c(x)$ and applying the
discrete column hypothesis gives a `HasSum` of
$a_{\rm disc}(c)r(c)$ with value `onLevi`. Applying this calculation
at every target inducing label proves `onLevi_eq`. This does not
provide the endoscopic indexing, the convergence estimates, or a
proof of the input transfer and extension identities.
