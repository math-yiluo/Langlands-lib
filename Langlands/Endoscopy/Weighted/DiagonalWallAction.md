# The decomposition group on the vanishing roots

Let $q$ be a closed point on the normalization of the first chart in the finite
lift. Assume `SimpleWall` for $i$ at $q$, and put $\alpha=\alpha_i$.
`wallSign` is the character with values in $\mathbb Z^\times$ of the
**full** decomposition group over the quotient chart on the pair
$\{\alpha,-\alpha\}$. It takes value $1$ exactly at elements fixing $\alpha$.
The group also centralizes the reflection in $\alpha$ in its lattice action.

These facts follow from the integral action in `DiagonalNormalizationAction`
and the description of a single wall in `DiagonalAmbientWall`. The coset
condition on the toral action expresses each operator as a product of a Weyl
operator and a datum automorphism. Thus it sends a root to a root and
intertwines the corresponding reflections. If the operator lies over an
element stabilizing $q$, equivariance of the integral vector shows that
the image root still vanishes at $q$. Only $\pm\alpha$ can do so, and both
have the same reflection. The coroot pairing distinguishes the two roots
on the integral lattice. `oppositePairSign` constructs the character for
any such pair, by checking multiplication on the two possible images.

For an `InvariantCut` defining the original Levi $M$, `wallSign_trivial_outside`
proves that this character is trivial if $i\notin M$. The cutting functional
is invariant under both the original Levi Weyl group and the original datum
action, hence under the enlarged toral action. A sign reversal would force
its value at $\alpha$ to vanish, putting $i$ in $M$.
