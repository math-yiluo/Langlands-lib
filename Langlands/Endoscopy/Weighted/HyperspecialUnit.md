# The hyperspecial test and its ambient Haar measure

Let the reductive special fibre at the hyperspecial vertex have dimension
$d_0$ and $n$ rational points over the field of order $q$.
Waldspurger, *Endoscopie et changement de caractéristique*, Lemma 3.1.1
(preprint p. 29), assigns the hyperspecial subgroup mass
$$
a=n/(\sqrt q)^{d_0}.
$$
This is `hyperspecialMass q n d₀`. The lemma `hyperspecialMass_pos` proves
positivity for positive $n,q$ by positivity of the square root and powers.
The unit of Waldspurger, *Endoscopie et changement de caractéristique.
Intégrales orbitales pondérées*, §8.5 (p. 1815), is constant of value
$a^{-1}$ on the special-fibre Lie algebra. Inflation as in §5.2 (p. 1785)
gives `facetUnit a U`, equal to $a^{-1}1_U$ on the whole Lie algebra for
the depth-zero lattice $U$. Its pullback is the same multiple of the
orbit test by evaluation on a coset representative
(`orbitFunction_facetUnit`).

## A single ordinary orbit

Let $L$ be a finite dimensional Lie algebra over a nonarchimedean local
field $F$. The endomorphism $\operatorname{ad}(x)$ kills its kernel,
so it induces an endomorphism of the quotient by the kernel.
`lieDiscriminant F x` is its determinant. For regular semisimple $x$ this
is the determinant on the quotient by the Lie centralizer in §5.2.
`lieDiscriminantFactor` takes the square root of its absolute value with
$|\pi|=q^{-1}$, in agreement with §3.3 of the first paper (preprint p. 31).

For the stabilizer $H$ of $x$ under a left action of $G$ and a measure
$\nu$ on $H\backslash G$, `weightedLieIntegral F G x ν μ Y f` is
$$
J(\nu,\mu,Y,f)=
|\det(\operatorname{ad}(x)\mid L/\ker\operatorname{ad}(x))|^{1/2}
\int_{H\backslash G}\operatorname{vol}_\mu
(\operatorname{conv}\{Y_i(g)\}_i)\,f(g^{-1}\cdot x)\,d\nu(g).
$$
There is a single square-root factor. For the adjoint action, the unit
test, and the projected negatives of the local heights, this is the
ordinary-orbit expression used in comparing with Halleck-Dubé, §16,
pp. 149–150, Definition 16.1 through Proposition 16.3. We treat each
ordinary orbit before multiplying by its variation character. The
normalization comparison works for general actions and finite height
families, without regularity of the element.

## Change of normalization

`HyperspecialUnitStatement` states the following consequence of
`IntegralNormalizationStatement`. Assume $G$ is locally compact and
$H$ is closed. Use Borel measurable structures, two regular Haar
measures on each group, right invariance also on $H$, and compatible
quotient measures $\nu,\nu'$ for the two pairs. Suppose masses of
subgroups $K\subset G$ and $T\subset H$ change from $1,1$ to $a,h>0$.
Use a real linear isomorphism $e:V\to W$ between the finite dimensional
weight spaces, with $\mu'=c\,e_*\mu$ for the additive Haar measures,
and set $Y'_i(g)=t(g)+r e(Y_i(g))$ with $c,r>0$.
Then
$$
\nu'=(a/h)\nu,\qquad
J(\nu',\mu',Y',a^{-1}1_U)=
\frac{c}{h}r^{\dim V}J(\nu,\mu,Y,1_U).
$$
The integral comparison assumes integrability of the original product
of the weight and the orbit test and includes integrability of the new
product. The quotient measure conclusion holds independently of this
assumption.

The module proves `haar_eq_smul_of_mass` by evaluating Haar uniqueness
on the set of original measure one. It proves `normalizationFactor_unit`
by regrouping $a$ with its inverse. Thus the ambient mass cancels,
whereas a change of centralizer measure still contributes $1/h$.
The combined statement is posed here. Applying it at a particular
hyperspecial vertex requires the mass equalities, the height and real
measure comparison, and the integral lattice in that application.
