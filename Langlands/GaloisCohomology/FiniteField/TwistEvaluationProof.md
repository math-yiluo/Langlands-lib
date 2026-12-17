# Continuous first cohomology and twisted classes

`Langlands.ProfiniteCohomology.twistEvaluation` proves
`TwistEvaluationStatement` by combining geometric Frobenius evaluation
with character extension on twisted coinvariants. The comparison keeps
the evaluation convention of [the statement](TwistEvaluation.md).

Let $\gamma$ be geometric Frobenius and $\sigma$ its action on $P$.
Apply [`geometricEvaluation`](GeometricEvaluationProof.md) to the smooth integral
representation $A=\texttt{twistModule}\ k\ P$ over `ULift ℤ`. This gives
an additive isomorphism from continuous $H^1$ to the torsion subgroup of
$A/(\rho(\gamma)-1)A$, sending $[z]$ to the class of $z(\gamma)$.

In multiplicative notation the image of $\rho(\gamma)-1$ consists of
$\sigma(h)/h$. The lemma `twistRange` identifies this image with the
range of `twistChange` by using $h^{-1}$ in both directions. Indeed,
$$
  \frac{h^{-1}}{\sigma(h^{-1})}=\frac{\sigma(h)}{h}.
$$
Thus `QuotientAddGroup.quotientAddEquivOfEq` gives an isomorphism $q$
from the additive quotient to the additive form of `TwistCoinvariants σ`.
It preserves each representative. The proof restricts $q$ to torsion
using `AddEquiv.map_torsion`, composes with the additive evaluation and
writes the result multiplicatively as $e$. Applying $q$ to the evaluation
formula gives $e([z])=\texttt{twistClass}\ \sigma\ (z(\gamma))$.

Now suppose $c:P\to B$ is surjective and equivariant, $B$ is finitely
generated and the Lang map $h\mapsto h/\sigma(h)$ is surjective on
$\ker c$. Apply [`coinvariantExtension`](../../GroupTheory/CoinvariantExtension.md) to
$\kappa\circ e^{-1}$ on the torsion subgroup. Its extension $\chi$ to all
twisted classes has finite order and finite image. Substitution of $e(x)$
into the extension formula gives
$\chi(e(x))=\kappa(e^{-1}(e(x)))=\kappa(x)$.
