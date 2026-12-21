# Profinite extensions representing classes of the rigid band

T. Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, `kaletha-global-rigid-inner-forms-2018`,
PDF SHA-256 `01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.5 Definition 3.5.4 p. 41 and §3.6 p. 42, takes a profinite extension
in the isomorphism class given by a continuous degree-two class $\xi$.
`Langlands.Endoscopy.Rigid.Global.BandH2.extension` implements this step
for an arbitrary $\xi$. Choosing the canonical $\xi$ by its arithmetic
conditions is a separate question.

## Continuous classes

Write $P=P_{\dot V}(\bar F)$ with the [inverse limit topology](Band.md)
and $\Gamma=\operatorname{Gal}(\bar F/F)$. `BandCocycle` uses a
[normalized two-cocycle](../../../GroupTheory/CocycleExtension.md)
$c:\Gamma\times\Gamma\to P$ and requires it to be continuous. Normalization
means $c(1,1)=1$, which implies $c(1,\sigma)=c(\sigma,1)=1$. The cocycle
identity is

$$
c(\sigma,\tau)c(\sigma\tau,\rho)=
  \sigma(c(\tau,\rho))c(\sigma,\tau\rho).
$$

`BandH2` is the quotient by the relation that some continuous $b:\Gamma\to P$
satisfies

$$c(\sigma,\tau)b(\sigma\tau)=b(\sigma)\sigma(b(\tau))d(\sigma,\tau).$$

Inverting or multiplying cochains gives symmetry or transitivity. Continuity
is imposed with values in the full band, allowing the finite coordinates
to be locally constant with different levels of constancy.

## Extension and section

`BandCocycle.extension` uses the product topology on $P\times\Gamma$ with
multiplication

$$(p,\sigma)(q,\tau)=(p\sigma(q)c(\sigma,\tau),\sigma\tau).$$

The Library construction supplies the topological group law, exactness,
and conjugation action on $P$. The product description gives compactness,
total disconnectedness and the Hausdorff property, as required by
[`PExtension`](Cohomology.md). The continuous section $s(\sigma)=(1,\sigma)$
recovers $c(\sigma,\tau)$ as $s(\sigma)s(\tau)s(\sigma\tau)^{-1}$ in the
kernel. Choosing a representative of a class yields `BandH2.represents`.

`PExtension.Represents` uses such a section and factor set in an arbitrary
extension. Two continuous sections $s,t$ have $s(\sigma)=b(\sigma)t(\sigma)$
for a continuous band-valued $b$ because the inclusion of the compact kernel
is an embedding. Inserting this identity in the factor sets gives the displayed
cohomology relation and `PExtension.represents_unique`. Conversely,
`BandCocycle.exists_equiv` uses [the cochain map](../../../GroupTheory/CocycleMap.md)
$(p,\sigma)\mapsto(p b(\sigma),\sigma)$ to identify the two cocycle
extensions over $\Gamma$ and under $P$.
