# Descent of the finite transfer morphism

`Langlands.Ngo.twistedTransfer` proves [TwistedTransferStatement](TwistedTransfer.md).
Let $S$ be a scheme over a Noetherian commutative ring $R$. Given the two
outer torsors with their common reduction `d.P` and the toral twists `A`
for $G$ and `B` for $H$, there is a unique morphism
$\nu\colon\mathfrak c_H\to\mathfrak c_G$ over $S$ satisfying the common
frame formula below. Every morphism satisfying it is finite.

## Equivariance before twisting

Write $L$ for the character lattice and $C$ for the symmetric algebra of
$R\otimes_{\mathbb Z} L$ over $R$. The split morphism $\nu_0$ comes from
`TorsorDatum.transferInclusion`, the inclusion $C^{W_G}\hookrightarrow C^{W_H}$.
The scheme actions use the inverse automorphisms on functions. If two
root datum automorphisms agree on $L$, so do their inverses. The square of
ring maps formed by their actions and the inclusion therefore commutes,
as one sees by evaluating both composites in $C$. Applying `algSpec`
contravariantly gives `toralTransfer_transport`.

For $p\in\pi_0(\kappa)$, `kappaOH_weight` identifies the action of $o_H(p)$
on $L$ with that of $\theta(p)=w(p)o_G(p)$. Here $w(p)\in W_G$ acts
trivially on the ambient quotient by `toralBaseTransport_weyl`.
Thus `TorsorDatum.transfer_equivariant` gives
$$
\nu_0\circ o_H(p)=o_G(p)\circ\nu_0
$$
on the split bases, where each based automorphism denotes its induced action.

## The common frame formula

Pull back $\nu_0$ along $S\to\operatorname{Spec}R$ to obtain $\nu_S$.
Read both sets of charts in frames of `d.P` using `TwistedSpace.restrict`
with `E.overH` and `d.overG`. For every $S$-scheme $T$, every common frame
$s$ over $T$ and every $T$-point $x$ of the pulled-back split endoscopic
base, `TorsorDatum.IsTransfer` requires
$$
\nu\bigl(\operatorname{chart}_H(s,x)\bigr)
  =\operatorname{chart}_G(s,\nu_S(x)).
$$
Pullback preserves the equivariance square, so [twistMap](../EtaleTwistMapProof.md)
gives existence and uniqueness for precisely this formula.

For finiteness, `finite_weylGroup` supplies the ambient Weyl group hypothesis
of [toralTransferFinite](../ToralTransferProof.md). Applying it to
`kappaRootSubdatum` gives finiteness of $\nu_0$. For any $\nu$ satisfying
the formula, [TwistedSpace.IsTwistOf.property](../ToralTwistCoverProof.md)
identifies the map in étale charts with a base change of $\nu_0$ and
descends finiteness to the whole target.

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Publ. Math. IHÉS **111** (2010), §1.9, printed pp. 18–19, gives the simultaneous
reduction and the Weyl correction in Lemma 1.9.1. Section 1.11.2, p. 22,
uses finiteness on the whole base. The proof here works with the supplied
twists over $S$. Étaleness on the regular semisimple open is a separate assertion.
The published PDF is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
