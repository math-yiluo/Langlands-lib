# Pinned transport of Jacquet functionals on block inductions

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, §3.2, pp. 65–66, compares the Whittaker functional on an induced
representation with the one for its pinned twist. The equality on p. 66
uses the Jacquet integral of §1.8, p. 27. It is also the normalization
comparison needed on the inducing factors in §3.4, p. 72.

`PinnedJacquetStatement` states this calculation for a standard block shape
$D$ over a $p$-adic field. Let $e_i:\pi'_i\simeq\pi_i$ be equivalences on
its blocks. The pinned twist reverses these blocks, twists their actions
by inverse transpose with the alternating pinning and the field involution
$c$, and takes $t$ to $\theta t=(-t_{i^{\rm rev}})_i$. Write $P_t$ for the
pinned pullback of sections and $E$ for the tensor product of the $e_i$.
Assume $\psi\circ c=\psi$ and
$\omega_\theta\circ\mathrm{thetaTensor}\circ E=\omega'$. For Jacquet
families attached to these tensor functionals the statement is

$$
 \Omega_\theta(\theta t)\big(P_t\, I_t(e) f\big)=\Omega'(t)(f)
$$

for every complex parameter $t$ and section $f$. Both evaluations use
`source` to identify the induced model with the section model of the
Jacquet family. `JacquetFamily` requires nonvanishing, analyticity on flat
sections along lines, and agreement with the integral in convergence
regions. Existence of such families is a separate question.

The same additive Haar measure on the field supplies all scalar entry
measures in both `jacquetCell` integrals. This includes the self-dual
choice. In the change of variables by the pinning, the upper radical of
$D^{\rm rev}$ goes to that of $D$ and their integral points correspond.
The two radicals have the same number of scalar entries, so their compact
open integral subgroups have equal volume. The pinned representatives
correspond as in Lemma 3.2.1 and the entrywise character is invariant.
The continuation argument can use a line through $t$ whose direction has
strictly decreasing real parts, since negative reversal preserves this
condition. These observations explain the exact scalar in the proposed
identity. This file states the identity and does not prove it.
