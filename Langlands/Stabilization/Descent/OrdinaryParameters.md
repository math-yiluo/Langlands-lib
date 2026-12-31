# The ordinary stable-class map in a prescribed Borel pair

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.1.1 (1)–(4), pp. 749–750, VII.1.2, pp. 751–756
(especially the proposition on p. 752), and VII.1.3, pp. 756–757.
The source is `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

Fix a number field, a connected reductive group with twist at a rational
origin, a twisted inner form `D` into the quasi-split chart, and a frame
`A` there. `chiOrd` selects the unique map characterized by ordinary
prenorms in [`mwPrenormRealization`](../TwistedElliptic/MWPrenormRealizationProof.md).
The domain is the stable quotient of the entire rational quasi-semisimple
locus. The codomain `MW.Stab A D` retains classes even when the rational
fibre is empty. No special prenorm is needed.

## Normalized action

For a rational point $r$, choose any $x$ taking it to a point $q$ of
the framed torus, in the sense that $q$ is `D.translate x (geometricPoint r.val)`.
This amounts to using the Borel pair transported back from the frame.
Put $b_\sigma=xu_\sigma\sigma(x)^{-1}$, the translated cochain of `D`.
`Readout r x p` requires $\mu=[q]$ in the coinvariant torus and, for each
$\sigma$, a normalizer lift $n$ of $\omega(\sigma)$ with

$$
 n\sigma(q)\theta^*(n)^{-1}=z_\sigma q,\qquad
 n b_\sigma^{-1}\in G_q^\circ.
$$

It also requires that $g\mapsto n\sigma(g)n^{-1}$ preserve membership in
the framed Borel on $G_q^\circ$. Here $G_q^\circ$ denotes `L.connectedPoints q`.
The lifts may be chosen separately. The same $x$ must work throughout.
The connected correction allows the torus of the chosen pair to move
under Galois. This is the correction in VII.1.2 expressed before forgetting
the transporter, as in [`MW.Associated`](../TwistedElliptic/MWAssociation.md).

`BasedAction` records that any lift satisfying the based transport condition
carries the connected centralizer to itself after Galois transport, and
induces $\rho_\sigma=\omega(\sigma)\sigma$ on the coinvariant torus.
The equation $\rho_\sigma\mu=[z_\sigma]\mu$ uses the inverse translation
$[z_\sigma]^{-1}$ for the Galois action on the twisted origin (p. 752).
The positive system is preserved as a set. Simple roots may be permuted.
The assertion concerns the Borel test and the torus action. It does not
choose root vectors or assert that the lifts themselves form a cocycle.

## Statement

`OrdinaryParametersStatement` asserts injectivity and the evaluation
formula for every ordinary prenorm with any associated positive pair.
It gives existence and uniqueness of the positive pair for each prescribed
$x$ as above and identifies its class with `chiOrd` at $r$. For any two
such choices the pairs are based conjugate exactly when the original
points are stably conjugate. This expresses independence of the chosen
pair after passing to classes. Only under the joint hypotheses that the
group is quasi-split and the twist geometrically inner does the statement
assert bijectivity and the stronger `MW.Realizes` conclusion for every
positive representative, with the translated cochain itself as lift.
These are the conclusions of VII.1.3 in the transporter convention of
[`MWRealization`](../TwistedElliptic/MWRealization.md).
