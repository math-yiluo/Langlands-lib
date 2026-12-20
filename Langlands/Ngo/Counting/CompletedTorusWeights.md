# Character transport for a completed torus quotient

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.4 and
Proposition 8.2.5 (pp. 143–144), transports a character of local first
cohomology to the Picard side. `CompletedTorusWeightsStatement` states the
character calculation for a torus in complex coefficients. It uses the
cocharacter description of components from Lemma 3.9.4 (p. 51). The
inversion below expresses the relation between geometric Frobenius and the
local cup normalization in `GeometricTorusClassStatement`.

Let $F$ be a nonarchimedean local field, $L$ its completed maximal
unramified extension and $s$ the action of a lift of geometric Frobenius.
For a torus $T$ with a smooth affine integral model $M$ having geometrically
connected fibres put $P=T(L)/M(\mathcal O_L)$ and $B=P/(s-1)P$. Write $Y$
for the cocharacter lattice. The statement supplies the comparison
$b:H^1(F,T)\simeq B_{\rm tors}$ by Frobenius evaluation and
$c:B\simeq Y_\Gamma$ by the component formula. It retains the completed
point map and the factorization through the quotient for a neutral model.

`IsTwistCharacterComparison` specifies a unique cup-normalized class map
$d$ with $c(b(y))=d(y)^{-1}$ in multiplicative notation. If $\kappa$ is a
Galois-fixed complex character of $Y$, the character of $B$ obtained by
evaluating $c$ at $\kappa^{-1}$ restricts on torsion to the transport by
$b$ of the character $y\mapsto\kappa(d(y))$. This is the sign needed when
using the positive transporter class in `GeometricLie.classWeight`.
Every complex character of $H^1(F,T)$ admits such an extension. Uniqueness
is asserted for the class map, with no uniqueness assertion for the lift
of a character to the full lattice.

The scope here is the weight in the local formula. The orbital integral,
its Haar volume factor and the comparison with the geometric quotient
require further arguments.
