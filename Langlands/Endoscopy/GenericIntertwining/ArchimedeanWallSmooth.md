# A regular inverse pair on smooth induction

`Wall.specialize_smooth` is a sufficient criterion for the specialization
step in same-Levi normalization as in AGIKMS, arXiv:2410.13504v3,
§1.7 p. 25 and Appendix A.6 p. 151. It works with the smooth induced spaces
and their group actions, including at the point where the unnormalized
families or the normalizing scalars could be singular.

## What the criterion assumes

Let $p,q$ be curves of exponents for two parabolics of a real reductive
group. Use unitary inducing representations and smooth intertwiners $A(z)$
from the fiber at $p(z)$ to that at $q(z)$ and $B(z)$ in the opposite
direction. Fix a point $a$ and a nontrivial filter approaching $a$ through
other points on which $p,q$ converge to $p(a),q(a)$. The filter allows,
for instance, an approach along a unitary line. Assume the following.

* In the fixed pictures at $p(a),q(a)$ the two operator families satisfy
  `Poles` at $a$. This requires `HasPoleBound` for the image of each smooth
  input. The normalizing scalars $c,d$ are meromorphic at $a$.
* On a punctured neighborhood, the unnormalized compositions in both orders
  equal $m(z)$ times the identity on the corresponding **moving** spaces and
  $c(z)d(z)m(z)=1$.
* Eventually on the approach filter, the original operators are paired for
  the Hilbert induction inner products and $d(z)=\overline{c(z)}$.

The product, pairing and scalar comparisons are separate inputs to this
criterion. In particular, the criterion does not identify the Plancherel
scalar for any choice of Haar measures.

## Values, inverse identities and tests

The theorem produces smooth intertwiners $S,T$ at $a$ which are inverse
to each other. Each is a `SpecialValue`. This means it is continuous in the
smooth topology of `SmoothInductionTopology`, preserves the norm of the
Hilbert embedding, and gives a regular value of its scalar multiple in the
fixed picture. The families `normalized A c a S` and `normalized B d a T`
use these intertwiners at $a$ and the scalar multiples elsewhere. They are
inverse throughout some neighborhood of $a$. `SpecialValue.analyticAt`
gives analyticity at $a$ of `pictureCoefficient` for every smooth input at
the base exponent and every continuous linear functional on the Hilbert
target at its base exponent.

## Proof

Flat transport cancels in compositions and leaves restriction to the maximal
compact subgroup unchanged. Realizing both Hilbert pictures inside the same
$L^2$ space therefore also transports the pairing. For use of
`Wall.specialize`, polynormability follows by inducing the topology from
the tuple of compact derivative words. Completeness uses unitarity of the
inducing representations. First countability gives a countably generated
additive uniformity and hence the Baire property for these complete spaces.

The abstract specializations are continuous by `continuous_of_isometry`.
On the approach filter the scalar product and pairing identities give
isometries. Thus `Regular.vary` supplies convergence for varying inputs,
and `intertwines_of_picture_limit` gives equivariance for the entire group.
Finally, away from $a$ the inverse identities on the moving spaces follow
directly by rescaling the product. At $a$ they hold by the inverse identities
of the specialized linear equivalence.
