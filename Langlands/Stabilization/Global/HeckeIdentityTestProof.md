# A Hecke test taking the value one at the identity

`heckeIdentityTest` proves [HeckeIdentityTestStatement](HeckeIdentityTest.md).
The construction gives a test nonzero at the identity for
[Hecke assembly](HeckeAssembly.md) when the local symmetries are identities,
the central subgroup is trivial and the twist separates the infinite and
finite factors.

## The infinite factor

Write $K$ for the prescribed compact subgroup at infinity and $L$ for
its image under the infinite component of the twist. The latter is compact
by continuity. Choose a smooth compactly supported function $b$ equal to
one on a neighbourhood of $KL$. The proof first encloses $KL$ in the
interior of a compact set and uses `exists_contMDiffMap_one_nhds_of_subset_interior`
to obtain such a cutoff.

With Haar measures of mass one, form
$$
 a(x)=\int_K b(k^{-1}x)\,dk,\qquad
 h(x)=\int_L a(x\ell)\,d\ell.
$$
The support of $a$ lies in $K\operatorname{supp}(b)$. Left invariance of
Haar measure gives left $K$-invariance of $a$. The proof applies the same
averaging lemma to $x\mapsto a(x^{-1})$ over $L$ and then inverts the
argument again. This gives the displayed $h$ with compact support and right
$L$-invariance. Left averaging preserves any right invariance, so the two
inversions carry the left $K$-invariance of $a$ through to $h$. For each
$\ell\in L$ and $k\in K$, $k^{-1}\ell\in KL$, hence $a(\ell)=1$ and
$h(1)=1$.

Connected reductivity supplies the smooth Lie group structure on the
infinite adelic points. In each average, `compactManifoldVectorIntegral`
gives smoothness by restricting the second variable of a jointly smooth
kernel to the compact subgroup via its continuous inclusion.
`isPlotSmooth_iff_contMDiff` then gives the required plot smoothness.

## The finite factor and the two actions

Set $f(a,b)=h(a)\mathbf 1_U(b)$ in the adelic product coordinates.
The open subgroup $U$ is clopen and lies in the compact $K_f$, so it is
compact. Its indicator is locally constant. The product decomposition
puts the support of $f$ inside the compact product of the support of $h$
with $U$. Each infinite slice is a scalar multiple of $h$, and ordinary
right translation by $U$ fixes $f$.

`SeparatedInfinity.twist` makes the finite component of a twisted infinite
element trivial, and conversely for a twisted finite element. Thus the two
infinite translation families in [HeckeData.HasBound](Hecke.md) are constant
as functions of $k\in K$. The span of the constant function one contains
both. For the finite actions the proof uses the open subgroup
$U\cap\theta_f^{-1}(U)$, where $\theta_f$ is the finite component of the
twist. Its elements act on the left through $U$ and on the right through
their images in $U$. This works even if $\theta_f$ does not preserve $U$.

The trivial central subgroup makes the character law automatic. For the
identity local symmetries, equality at all places gives equality of adelic
points. This proves membership in the symmetric Hecke space. Since
$1\in U$, we have $f(a,1)=h(a)$, giving both the prescribed unscaled
finite factor and $f(1)=1$.
