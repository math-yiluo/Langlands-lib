# Positive parameters at a prescribed transporter

`ordinaryParameters` proves [`OrdinaryParametersStatement`](OrdinaryParameters.md).
The parameter conventions are those of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.1.1 (1)–(4),
pp. 749–750. The comparison uses VII.1.2, pp. 751–756, especially the
proposition on p. 752, and the quasi-split inner case of VII.1.3,
pp. 756–757. The source is `moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## Correcting the cochain

Fix a rational quasi-semisimple point $r$ and a transporter $x$ into the
framed torus. Write $q$ for the translated point, $H_q$ for the geometric
points of its connected centralizer, and $b_\sigma=xu_\sigma\sigma(x)^{-1}$
for `D.translatedCochain x`. The proof of `existsUnique_readout` takes
$\mu=[q]$ in the coinvariant torus. Rationality gives the descent equation
for $(q,b)$ by `twistedInnerForm_forall`. In these coordinates the equation
reads

$$
b_\sigma\sigma(q)\theta^*(b_\sigma)^{-1}=z_\sigma q.
$$

Apply `descent_step` from [the association proof](../TwistedElliptic/MWAssociationProof.md)
to this particular cochain. For each $\sigma$ it gives a normalizer lift
$n_\sigma$ satisfying the same transport equation, with
$n_\sigma b_\sigma^{-1}\in H_q$, and preserving the induced Borel after
Galois transport. Its Weyl element $w_\sigma$ aligns the chambers and
satisfies $w_\sigma\sigma(\mu)=[z_\sigma]\mu$. The factor on the right
accounts for the inverse central translation of the origin on p. 752.

The cochain $b$ is locally constant and `defect_translatedCochain` gives
it the same central defect as $u$. Thus `weyl_locallyConstant` and
`weyl_cocycle` apply to the corrected lifts. They give local constancy
and the cocycle identity for $w$. The alignment at $q$ gives positivity
at every representative of $\mu$ by `MW.Raw.positive_iff`.

For uniqueness, `represents_unique` first identifies the two torus
coordinates. For lifts $n,m$ of two readouts at the same $x$,

$$
nm^{-1}=(nb_\sigma^{-1})(mb_\sigma^{-1})^{-1}\in H_q.
$$

Their Weyl elements therefore lie in the same left coset of the local
Weyl group. Both align the chambers from $\sigma(q)$ to $q$, so
`Aligned.unique` identifies them. `Readout.unique` concludes by
`MW.Raw.eq_of_data`. The positive parameter is unique even though the
individual normalizer lifts may vary.

## The action and the ordinary class

For any lift $n$ satisfying the two transport tests of `BasedAction`,
`MW.Local.geometry` identifies $H_q$ with $H_{\sigma(q)}$ by Galois
transport and carries the latter back to $H_q$ by conjugation by $n$.
The central factor $z_\sigma$ leaves the centralizer unchanged. On torus
points, `Represents.galois` followed by `Carries.represents` gives the
coordinate $w_\sigma\sigma([t])$ of $n\sigma(t)n^{-1}$. This proves
`basedAction` together with the fixed-coordinate equation `Raw.fixes`.
It does not require a cocycle of normalizer lifts or a choice of root vectors.

Let $X$ be any ordinary prenorm of $r$, with transporter $y$. The single
transporter $k=xy^{-1}$ takes its point to $q$ and its cochain to $b$,
since

$$
k a_\sigma\sigma(k)^{-1}
=xy^{-1}(yu_\sigma\sigma(y)^{-1})\sigma(xy^{-1})^{-1}=b_\sigma.
$$

The same correcting lifts thus witness `MW.Associated X p` for the
readout $p$ (`Readout.associated`). For every associated parameter,
`chiOrd_of_associated` combines the ordinary prenorm formula of
[`mwPrenormRealization`](../TwistedElliptic/MWPrenormRealizationProof.md)
with `MW.parameter_of_associated` to give $\chi_{\rm ord}([r])=[p]$.

Choose ordinary prenorms by `prenormExistence` for each of two points.
By `prenorm`, stable conjugacy is equivalent to equivalence of the two
prenorms. By `mwAssociation` this is conjugacy of the readouts, and
`MW.Raw.criteria` identifies it with based conjugacy. The injectivity
of `chiOrd` follows from `mwPrenormRealization` without a special prenorm
hypothesis. The same theorem gives rational realization with the translated
cochain itself as lift and bijectivity under the joint assumptions that
$G$ is quasi-split and the twist is geometrically inner.
