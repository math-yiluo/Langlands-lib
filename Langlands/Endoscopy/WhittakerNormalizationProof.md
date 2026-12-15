# Normalizing a twisted equivalence on the Whittaker line

`Langlands.Endoscopy.whittakerNormalization` proves `WhittakerNormalizationStatement`
from [ArthurExtensionStatement](ArthurExtensionStatement.md). It concerns the
module carrying the functional. The argument works over any field and uses the
scalar automorphism hypothesis directly, without assuming that the Whittaker
coefficient map is injective.

## Rescaling the given equivalence

Let $S I(g)=I(\theta g)S$ and let $\Omega$ span the line of $(N,\chi)$-equivariant
functionals. For $n\in N$ choose $m\in N$ with $m=\theta n$ and $\chi(m)=\chi(n)$.
Then

$$
(\Omega\circ S)(I(n)x)=\Omega(I(m)Sx)=\chi(n)\Omega(Sx).
$$

Thus `pull`, the functional $\Omega\circ S$, lies on the same line and equals
$a\Omega$ for some $a\in k$. If $a=0$, surjectivity of $S$ forces $\Omega=0$,
contrary to hypothesis. Composing $S$ with `LinearEquiv.smulOfNeZero` for
$a^{-1}$ gives a linear equivalence $T=a^{-1}S$. Linearity of $I(\theta g)$
preserves the intertwining equation under this rescaling, and
$\Omega(Tx)=a^{-1}a\Omega(x)=\Omega(x)$.

## Comparing normalized operators

Every functional $\ell$ on the line is a multiple of $\Omega$, so $\ell T=\ell$.
Let $U$ be the operator of any `WhittakerTwist` for $\ell$. In particular,
$\ell U=\ell$ and $\ell\ne 0$. Applying the two intertwining equations gives

$$
UT I(g)=I(\theta^2 g)UT=I(g)UT.
$$

The equivariant automorphism $UT$ is therefore scalar, say $c$ times the
identity. Choose $y$ with $\ell(y)\ne 0$. From
$c\ell(y)=\ell(UTy)=\ell(y)$ we get $c=1$. This proves $UT=1$ for every such
$U$. Taking $U=T$ gives $T^2=1$. Evaluating $UT=1$ at $Tx$ now gives $Ux=Tx$,
which proves uniqueness across all choices of nonzero functional on the line.
