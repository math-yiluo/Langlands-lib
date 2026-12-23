# A local comparison from an adelic change of representatives

Kaletha, *Global rigid inner forms*, §3.5, pp. 39–40, compares band
cocycles through the inverse limit of the complexes of two tori in
(3.17). This module derives a local consequence of such a comparison.
Suppose $c,d$ are continuous adelic band cocycles and $w$ is a change
from `ofBand S c` to `ofBand S d`. For each $v$,
`AdelicComplex.Change.cochain` gives a continuous map
$b:\Gamma_v\to P(\bar F)$ satisfying

$$
 c_v(\sigma,\tau)b(\sigma\tau)=b(\sigma)
 (\operatorname{decomp}_v(\sigma)\cdot b(\tau))d_v(\sigma,\tau).
$$

Here $c_v,d_v$ restrict the arguments to the decomposition group and
apply `restrictBand` to the values. This homomorphism evaluates at
$(v,1)$ and transports the result back through `extendBand`. It is a
left inverse to `adelizeBand`. The maps `localComponent` take a global
geometric band point to its images in the first local tori along the
tower. These images detect equality and respect the decomposition action.

Write $t_n(\sigma),u_n$ for the two components of $w$ after local
specialization. Since both cocycles came from band points, the second
identity for $w$ gives $\sigma u_n=\operatorname{isog}_n(t_n(\sigma))u_n$.
Choose compatible lifts $l_n$ of $u_n$ by `IsogenyLift.ofCompatible`.
Then `corrected` is

$$t_n(\sigma)l_n/(\sigma l_n).$$

It lies in the kernel of the isogeny, is continuous, and is compatible
with the transitions. Exactness and injectivity of `embed` recover
unique band points at all stages. Their continuity follows from local
constancy of the corrected cochains. The tower equivalence and the
embedding of closures assemble these points into $b$.

`cochain_spec` evaluates the desired identity in each `localComponent`.
The first identity for $w$ gives it before correction, and the correction
factors on both sides reduce to $l_n/((\sigma\tau)l_n)$.
