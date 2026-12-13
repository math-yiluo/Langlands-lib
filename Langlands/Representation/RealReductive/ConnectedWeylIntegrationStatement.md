# Weyl integration for connected full groups

Let $G$ be a topologically connected linear real reductive group of inner
type with ${}^0G=G$. Fix a finite family of θ-stable Cartans whose
subgroups $H_j$ are pairwise nonconjugate under ${}^0G$ and whose regular
conjugates cover the regular locus. Choose Haar measure $\mu$ on
${}^0G$, bi-invariant Haar measures $\mu_j$ on $H_j$ and compatible
quotient measures $\nu_j$ on $H_j\backslash{}^0G$.

For $f$ integrable with respect to $\mu$ the formula is

$$
\int f\,d\mu=\sum_j |W({}^0G,H_j)|^{-1}
 \int_{H_j}|D(h)|\int_{H_j\backslash{}^0G} f(x^{-1}hx)\,d\nu_j(x)\,d\mu_j(h).
$$

Here $D$ is `weylDiscriminant` and the inner integral is
`cartanOrbitalIntegral`, with no additional normalization. The orbit
function is integrable for almost every $h$ in each Cartan subgroup.
The inner integral of the norm, multiplied by $|D(h)|$, is integrable on
that subgroup.

This adapts `WeylIntegrationStatement` to topological connectedness and
fullness, using the single Cartan formula in `AbelianCartanWeylIntegration`
and commutativity from `ConnectedCartanCommutativity`. It is the form
needed for the connected part of the identity limit argument.
