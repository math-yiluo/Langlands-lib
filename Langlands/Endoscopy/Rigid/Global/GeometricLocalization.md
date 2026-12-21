# Changing the field of geometric points in localization

The left column of diagram (3.20) in T. Kaletha, *Global rigid inner forms
and multiplicities of discrete automorphic representations*,
`kaletha-global-rigid-inner-forms-2018`, PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.6 pp. 43–44, contains the change of field
$P_{\dot V}(\bar F)\to P_{\dot V}(\overline{F_v})$ and the map (3.11)
from the local band. The construction here identifies the two geometric
point groups and writes (3.11) with values in the kernel of the global
extension. The namespace is `Langlands.Endoscopy.Rigid.Global`.

`LevelPoints.extend` applies the chosen embedding at $v$ to each value of
a homomorphism $M_i\to\bar F^\times$ in the [split model](Band.md).
Injectivity on units gives injectivity on points. Conversely, put
$n=\#M_i$. Every value of a point over $\overline{F_v}$ is killed by the
$n$th power map in the sense that its $n$th power is one. A primitive
$n$th root in $\bar F$ exists since the field is algebraically closed of
characteristic zero. Its image generates all $n$th roots in the target,
so each value has a preimage. Injectivity on units shows that these
preimages carry zero to one and sums to products. This proves
`extend_bijective` and defines `extendEquiv`.

Evaluation commutes with the transitions by precomposition. The inverse
bijections therefore commute with transitions as well. Both directions
are continuous on the discrete levels, giving the topological group
isomorphism `extendBand` on inverse limits.

`geometricLocalization` is the composite of
[the map on local geometric points](BandLocalization.md) and the inverse
of `extendBand`. The theorem `extendBand_geometricLocalization` recovers
(3.11) after extending the field again. `proj_geometricLocalization` gives
its finite factorization, trivial outside the corresponding set of places.
To check equivariance, apply the embedding to each character value and
use `bandLocalization_smul_eval` together with
$\iota_v(\operatorname{decomp}_v(\sigma)a)=\sigma(\iota_v(a))$.
The resulting `geometricLocalization_smul` uses the global action
restricted along `decomp ι v`.
