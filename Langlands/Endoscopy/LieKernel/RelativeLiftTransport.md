# Lift cocycles and the change of the splitting term

Let $d,e$ be ordinary diagrams over the same pair of Lie algebra points.
Write $g=h_e h_d^{-1}$ for the ratio of their lifts to the simply connected
cover of $S$. A `LiftCocycle` is a locally constant cocycle $r$ with values
in the cover torus of $e$ such that its image in the cover is
$$r_\sigma=g\,\sigma(g)^{-1}.$$

With $K$ a separable closure and $S$ smooth, `TorusComparison.nonempty_liftCocycle`
proves existence from a comparison. Apply `RegularChart.galois_mem_of_conj`
to the inverse identification of the target tori. This puts the projection
of the displayed expression in the second torus. The preimage property
of its cover torus gives the lift. Injectivity on points reduces the
cocycle identity to the group law in the cover and local constancy to
local constancy of the Galois orbit map of $g$.

## Splitting and dual data

Over a nonarchimedean local field, `CompatibleComparison.nonempty_transportedFactor`
constructs a `TransportedFactor` from a factor choice for $d$, a compatible
comparison $(\varphi,\varphi_{\rm sc},\psi)$ and a lift cocycle $r$.
The new dual element is $s_T\circ X_*(\varphi^{-1})$. Its restriction
$\kappa_e$ to the cover torus is Galois fixed. The new splitting term is
$$I_e=I_d\,\delta,\qquad \delta=\langle[r],\kappa_e\rangle.$$

Transport the endoscopic conjugator along $\psi$. The commutative square
of the two embeddings gives the required equality of dual elements on the
pinned endoscopic torus. Pull back the roots by $\varphi$ to transport the
$a$-data. `TorusComparison.rootValue` identifies these values with the
root differentials of $e$. The comparison on cover tori commutes with the
maps to the original tori, so the pulled-back cover data are compatible.

For a splitting cocycle $z$ of $d$, use `isSplittingCocycle_transport`
from `TransferFactor.DeltaIDeltaIIIOneTransportProof` (the splitting
calculation of Langlands–Shelstad, Lemma 3.2.B). The defining identity for
$r$ gives the new splitting cocycle $\varphi_{\rm sc}(z)r$. The same
module's `exists_fixedDual_transport` identifies the two restrictions by
pullback. Naturality of the Tate–Nakayama pairing evaluates the first
factor at $I_d$, and multiplicativity gives the displayed formula.
