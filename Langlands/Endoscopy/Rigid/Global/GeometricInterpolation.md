# Inserting an induced local unit in the geometric adeles

Kaletha, *Global rigid inner forms*, §3.5, p. 37, uses smooth induction
from the local Galois group to realize geometric local units and insert
them in the adelic coefficients. `GeometricAdeles.localUnit` implements
this insertion at a single place $v$. Its input is a locally constant
function $f:\Gamma_F\to\overline{F_v}^{\times}$ with
$f(\operatorname{decomp}_v(d)t)=d f(t)$. Its value under `evaluateUnit`
at $(v,t)$ is $f(t)$, and at $(w,t)$ for $w\ne v$ it is $1$.
`ext_units` gives uniqueness from these identities. The global Galois
action on the first tensor factor induces right translation on the
argument $t$ by `evaluateUnit_actUnits`.

For `exists_finite_function` consider the open set of $(s,t)$ such that
$f(st)=f(t)$. This set contains $\{1\}\times\Gamma_F$, so the tube lemma
and compactness supply a uniform neighborhood of the identity acting
trivially by left translation. By the Krull topology this contains the
subgroup fixing some finite Galois $E/F$. Restriction is onto with that
kernel, and a section therefore defines the descended function.

For field values, `exists_local` uses the embedding of $E$ into
$\overline{F_v}$ and restricts the decomposition map to $E$. The descended
function satisfies the equivariance identity on $\operatorname{Gal}(E/F)$.
`ShapiroInterpolation.existsUnique_expansion` expresses it in a conjugate
basis matrix with coefficients in $F_v$. The tensors obtained by putting
these coefficients at $v$ and zero elsewhere sum to the required element
of $\bar F\otimes_F\mathbb A_F$. The insertion `single` uses the ordinary
product at infinite places and the restricted product at finite places.

For unit values we apply the additive construction to $f-1$ and add $1$.
Repeating this for the pointwise inverse and evaluating the product at
every place and conjugate gives $1$. Joint injectivity on geometric adeles
then gives an inverse in the tensor ring itself.
