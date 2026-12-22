# Transport of adelic volume data along isomorphisms

This module moves the measure data of `AdelicVolume` (see [the volume on the norm-one rational quotient](AdelicVolume.md)) across an isomorphism $j\colon G\xrightarrow{\sim}H$ of group schemes over a number field $F$, and shows that the covolume of $G(F)\backslash G(\mathbb A)^1$ is unchanged. It is internal bookkeeping: the mathematics is the functoriality of adelic points, of rational characters and of the norm-one subgroup under an isomorphism, which the Library records for arbitrary morphisms in `Global.AdelicGroupPoints.map`, `Global.AdelicGroupPoints.mapNormOne` and `GroupScheme.characterRestrict`.

The namespace `AdelicVolumeTransport` describes the maps on points and computes
covolumes using fundamental domains. The namespace `AdelicVolume` provides
`m.transport κ` and computes the quotient mass by measure preservation.

## Maps and fundamental domains in `AdelicVolumeTransport`

### Isomorphisms induced by $j$

- `adelicIso j : G(𝔸) ≃ₜ* H(𝔸)` is `AdelicGroupPoints.map` along `j.hom`, with inverse along `j.inv`; `map_map_apply` and `map_id_apply` give the functoriality of `AdelicGroupPoints.map` needed for the two inverse laws.
- `normOneIso j` is the corresponding isomorphism $G(\mathbb A)^1\cong H(\mathbb A)^1$ of norm-one subgroups, built from `mapNormOne`.
- `characterEquiv j : X^*_F(G) ≃+ X^*_F(H)` sends $\chi$ to $\chi\circ j^{-1}$; `characterRestrict_characterEquiv` says that composing back with $j$ recovers $\chi$.
- `map_rationalNormOneSubgroup` says that `normOneIso j` maps the rational subgroup $G(F)$ of $G(\mathbb A)^1$ onto $H(F)$, and `mem_rationalNormOneSubgroup_iff` is the resulting membership criterion. Both use `affinePointsTarget_inv_hom`, the identity $j\circ j^{-1}=\mathrm{id}$ on points with values in an $F$-algebra.

### The transported datum

`transport m j` is the `AdelicVolume` on $H$ whose full measure is the push-forward of $dg$ along `adelicIso j`, whose norm-one measure is the push-forward of $dg^1$ along `normOneIso j`, whose character basis is the image of the basis of $m$ under `characterEquiv j`, and whose section is $v\mapsto j(s(v))$. The coordinate condition follows from `characterLog_map`: the logarithm of $j(x)$ evaluated at $\chi$ equals the logarithm of $x$ evaluated at $\chi\circ j$. The product decomposition $dg=((v,h)\mapsto s(v)h)_*(dv\,dg^1)$ is pushed forward along $j$, using that $j$ is a homomorphism. `transport_full` records the full measure.

### Covolumes

`covolume_transport` proves `(transport m j).covolume = m.covolume`. If $D$ is the measurable fundamental domain `LeftCosetSpace.fundamentalDomain` for the left action of $G(F)$ on $G(\mathbb A)^1$, then its image $j(D)$ is a fundamental domain for $H(F)$ acting on $H(\mathbb A)^1$ with the push-forward measure. By `LeftCosetSpace.discreteQuotientMeasure_eq` the quotient mass may be computed on any fundamental domain, and the push-forward measure of $j(D)$ is the measure of $D$.

`covolume_eq_of_full_eq` combines this with `AdelicVolumeProof.covolume_eq_smul`: for `AdelicVolume` data $m$ on $G$ and $n$ on $H$ and $c\in[0,\infty]$, if

$$n.\mathrm{full}=c\cdot j_*(m.\mathrm{full}),$$

then $\operatorname{covolume}(n)=c\cdot\operatorname{covolume}(m)$, with $c$ read as a real number (`ENNReal.toReal`). This compares a measure given on one group with a measure transported from an isomorphic group, for instance a centralizer torus identified with an ambient commutative group.

## Transport and the quotient measure in `AdelicVolume`

Let $F$ be a number field and $\kappa\colon G\xrightarrow{\sim}H$ an isomorphism of group schemes over $\operatorname{Spec}F$. This module moves the measure data of [`AdelicVolume`](AdelicVolume.md) from $G$ to $H$ along $\kappa$ and checks that the mass of the norm-one rational quotient does not change.

### Induced isomorphisms

- `AdelicVolume.adelicIso κ` is the isomorphism of topological groups $G(\mathbb A)\to H(\mathbb A)$ given by `AdelicGroupPoints.map` of $\kappa$, with inverse the map of $\kappa^{-1}$.
- `AdelicVolume.normOneIso κ` is its restriction $G(\mathbb A)^1\to H(\mathbb A)^1$ to the norm-one subgroups, given by `mapNormOne`.
- `AdelicVolume.normOneIso_mem_iff` shows that `normOneIso κ` maps the rational norm-one subgroup of $G$ onto that of $H$. It uses `mapNormOne_rationalNormOne` for $\kappa$ and $\kappa^{-1}$.
- `AdelicVolume.characterIso κ` is the additive isomorphism $X^*_F(G)\to X^*_F(H)$, $\chi\mapsto\chi\circ\kappa^{-1}$, given by `GroupScheme.characterRestrict`.

### The transported datum

For `m : AdelicVolume F G`, `AdelicVolume.transport m κ` is the `AdelicVolume F H` with

- full measure the image of `m.full` under `adelicIso κ`, and norm-one measure the image of `m.normOne` under `normOneIso κ`; both are Haar measures because the maps are isomorphisms of topological groups;
- the same rank, the character basis `m.basis` mapped by `characterIso κ`, and section $v\mapsto\kappa(m.\mathrm{lift}(v))$.

The coordinate condition follows from `characterLog_map`: the logarithm of $\chi\circ\kappa^{-1}$ at $\kappa(g)$ equals the logarithm of $\chi$ at $g$. The product decomposition is the image of the decomposition for `m` under $\mathrm{id}\times$`normOneIso κ` (`Measure.map_prod_map`). The instances `IsAffine H.X.left` and `LocallyOfFiniteType H.X.hom` are hypotheses of `transport` because the structure `AdelicVolume F H` requires them.

### Results

- `AdelicVolume.transport_full`: the full measure of `transport m κ` is `m.full.map (adelicIso κ)`. This holds by definition.
- `AdelicVolume.transport_covolume`: `(transport m κ).covolume = m.covolume`. The map `normOneIso κ` carries `m.normOne` to the norm-one measure of the transport and maps the rational subgroups onto each other. So `LeftCosetSpace.measurePreserving_discreteQuotientMeasure` shows that the induced map of quotients by the rational subgroups preserves the quotient measures, and the two quotients have the same total mass.

### Provenance

These are internal constructions. They express that the measure conventions of `AdelicVolume` are functorial for isomorphisms of group schemes: an isomorphism carries Haar measures, character lattices and the logarithm map $H_G$ to the corresponding objects of the other group, so it preserves the volume of $G(F)\backslash G(\mathbb A)^1$. The construction follows the automorphism case in `Langlands.TraceFormula.AdelicGroupAutomorphism`.
