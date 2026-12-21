# Localization of Levi subgroups, central tori and quasi-split twists

Arthur, *A stable trace formula I. General expansions*, §4, pp. 51–56,
equips a multiple group over a number field with a local product structure,
uses the quasi-split inner twist at every place and fixes a common central
induced torus. The homomorphisms, Levi subgroups and inner twists of multiple
groups are those of Arthur, *On the transfer of distributions. Weighted
orbital integrals*, §1, pp. 8–10. `GlobalMaps` records the compatibility
data needed to use these definitions with chosen local models. It does
not assert the existence of such choices.

## Maps on components

Let \(M,G\) be global \(K\)-groups with localization maps \(l_M,l_G\)
at \(v\), and let \(\theta\) and \(\theta_v\) be maps of their global
and local families. For every component \(i\) of \(M\),
`ComponentMap.Localizes` requires
\[
  \theta_v(l_M(i))=l_G(\theta(i)),\qquad
  \theta_{v,l_M(i)}\circ l_{M,i}
     = l_{G,\theta(i)}\circ (\theta_i)_{F_v}.
\]
The first equality identifies the two targets in the second equality,
which is an equality of group scheme morphisms over the completion.
`GlobalLeviEmbedding` requires this for a Levi embedding and its local
Levi embeddings. The Levi conditions, including which components belong
to the Levi, are imposed separately over each field.

## Central tori and extensions

`GlobalCentralTorus` specifies a central induced torus \(Z\) and
identifications \(Z_{F_v}\simeq Z_v\) intertwining the embeddings into
every localized component. `GlobalLeviEmbedding.Center` identifies the
torus in \(M\) with the torus in \(G\). The inclusion into \(G\) must
respect the embeddings over \(F\) and over every \(F_v\), using the
transport of this same identification. A character is separate data.

In `GlobalCentralExtension` the global and local quotient maps must
localize, and the kernels must be the tori of a single
`GlobalCentralTorus`. Exactness on each component is the fppf quotient
condition in `CentralExtension`. No splitting is required.

## The quasi-split component

`QuasiSplitTwist.enlarged` uses the given class of frames on
\(G\sqcup G^*\), with `none` indexing the added component. In
`GlobalQuasiSplitTwist` a localization of the enlarged family carries
the added component to the added local component. It uses the same
embedding of algebraic closures as the original localization. On every
original component both its group isomorphism and the isomorphism on
simply connected covers agree with those already chosen for \(G\).
