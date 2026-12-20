# Aubert duality under principal twisted GL transfer and ordered endoscopic transfer

The proof of AGIKMS, Theorem 5.4.1 (Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §5.4, pp. 102–103) obtains the endoscopic character relations at a co-tempered parameter $\psi$ from those at the tempered parameter $\hat\psi$, which is exchanged with $\psi$ by Aubert duality. For this it uses that the transfer of distributions commutes with Aubert duality. For the twisted transfer to $\mathrm{GL}_N$ (ECR1) it cites Xu, *On Moeglin's parametrization of Arthur packets for p-adic quasisplit Sp(N) and SO(N)*, Canad. J. Math. 69 (2017), Appendix A, (A.1). For the ordinary endoscopic transfer (ECR2) it cites Hiraga, *On functoriality of Zelevinski involutions*, Compositio Math. 140 (2004), Theorem 1.5, or the same (A.1).

This module states the two compatibilities as properties of the transfers in a `PacketTable.Transfers`, on finite virtual characters. It then proves that they, together with key-change conditions and the character relations at the tempered key, give the two conclusions `AubertFamily.Principal` and `AubertFamily.Endoscopic` of `LocalAubert`. The file proves neither compatibility. The matching relations are the abstract fields of `Transfers`, so the compatibilities are stated for whatever matching relations those fields carry.

## Virtual packets

`Spectrum.virtualPacket P Q s` is the formal finite combination
$$\frac{1}{|\mathrm{index}|}\sum_j \langle s, \pi_j\rangle\, [\pi_j]$$
of the irreducible labels of the packet `Q` at the parameter `P`, with the pairing at the class of `s` in the component quotient. `realize_virtualPacket` evaluates its realization `Spectrum.realize` on a test function. `realize_virtualPacket_add` identifies the realization at `s + P.sArthur` with `Spectrum.distribution P Q s`. `sArthur_eq_zero` shows that `sArthur` vanishes at a tempered key that the table presents, since every block then has Arthur dimension one. So at such a key `realize_tempered` identifies the realized virtual packet with the packet distribution, and `connectedValue_tempered` identifies its value at a connected test with `connectedValue`.

For a `Duality` `J`, `Duality.realize J P s` is the linear extension of `J.virtual P s` to finite combinations of irreducibles. `AubertRow.sum_eq` rewrites `AubertRow.sum` as `J.realize` of the virtual packet of the old packet `X.swap.old`.

## Change of coordinates along a swap

A `Swap x` has the same group at its original key as at `x`; `Swap.packetGroup_eq` records the equality of the packet groups. `Swap.test` and `Swap.connected` transport full and connected tests along it, and `Swap.connected_val` shows that the transport commutes with taking the underlying full test. `Swap.realize_old` shows that the realized virtual packet of `d.old` at a representative `s` equals the realized virtual packet of the original packet at any representative `s'` whose class corresponds to that of `s` under `d.quotient`, evaluated on the transported test. The heterogeneous-equality lemmas `theta_heq`, `connectedValue_heq`, `connected_cast_val` and `connected_val_heq` handle these transports.

## The two compatibilities

`Transfers.PrincipalAubert D x J Θ T` says, for twisted distributions `Θ` and `T` at the key `x`: for every finite virtual character `v` of the group of `x`, if `Θ f` equals the realization of `v` at `t` for every pair `(f, t)` matched by the principal twisted embedding `(D.L x).principal`, then `T f` equals `J.realize` of `v` at the trivial component, at `t`, for every such pair. With `Θ` the twisted character transferred from `v` and `T` its Aubert dual, this is the principal case of Xu's (A.1): transfer commutes with the Aubert involutions.

`Transfers.EndoscopicAubert D x J s` says: for finite virtual characters `v` of the group of `x` and `vp`, `vn` of the groups of the positive and negative ordered factors `(D.choice x s).pos` and `.neg`, if on every test `f` supported in the component `s` (`Spectrum.Support`) and every pair of connected tests `t` matching it under `D.E x s` the realization of `v` at `f` is the product of the realizations of `vp` and `vn` at the factor tests, then the same holds with `J.realize` of `v` at the component `s` and of `vp`, `vn` at the trivial component. This is Hiraga's Theorem 1.5, or Xu's (A.1), for the transfer from the product of the two factors, applied to the product `vp ⊗ vn`. The component `s` includes the outer component of the full even orthogonal group.

Both conditions carry no sign. Hiraga's involution $D_G = \sum_M (-1)^{r(M)}\, i^G_M \circ r^G_M$, summed over standard Levi subgroups $M$ with $r(M)$ the semisimple split rank of $M$, is $(-1)^{a(G)}$ times the involution of Xu, whose terms carry the sign $(-1)^{\dim A_P}$; here $a(G)$ is the dimension of a maximal split torus, and $r(M) = a(G) - \dim A_M$. So Hiraga's identity (proved there assuming the fundamental lemma) $D_G \circ \mathrm{Tran} = (-1)^{a(G)-a(H)}\, \mathrm{Tran} \circ D_H$ is equivalent to $\mathrm{inv}_G \circ \mathrm{Tran} = \mathrm{Tran} \circ \mathrm{inv}_H$ without sign. The conditions express the source statements when `J.virtual` is the character of the Aubert involution with Xu's normalization. In AGIKMS this is $\Theta_{D(\pi)} = \beta(\pi)\,\Theta_{\hat\pi}$, extended to the full orthogonal group through the component of the support. The structure `Duality` does not impose this normalization; the conditions refer to the given `J`.

## Key changes

The compatibilities compare characters at the co-tempered key `x`. The packet at `x` that enters `AubertRow.sum` is the old packet, which is the packet at the tempered original key of the swap. The two remaining conditions pass from `x` to that original key.

`AubertFamily.PrincipalKeys U D x h c Θ`: every pair `(f, t)` matched at `x` gives a test `f'` matched with the transported connected test `Swap.connected t` by the principal embedding at the original key, with `Θ f` equal to the twisted character `extendedTheta f'` of the original key.

`AubertFamily.EndoscopicKeys U D x h c cl s m`, for an `Alignment` `m` at `s`: every supported test `f` and matching pair `t` at `x` give, at the original key and the aligned representative `m.rep`, the support of the transported test `Swap.test f` and a matching pair `t'` whose positive and negative tests are those of `t` transported along the swaps of the two factor keys.

## The conclusions

`AubertFamily.principal_of_aubert` derives `U.Principal D x h c T` from `PrincipalAubert` for `Θ` and `T`, `PrincipalKeys` for `Θ`, the twisted character relation `D.ECR1` at the original key, and `B.Presents` at that key. The relation `ECR1` and `realize_tempered` identify `Θ` with the realized original packet on matched pairs, and `Swap.realize_old` turns this into the realized old virtual packet at `x`. `PrincipalAubert` then gives `T` as its dual, which is `AubertRow.sum` by `AubertRow.sum_eq`.

`AubertFamily.endoscopic_of_aubert` derives `U.Endoscopic D x h c cl` from `EndoscopicAubert` at every `s`, an alignment satisfying `EndoscopicKeys` at every `s`, the relation `D.ECR2` at the original key and `B.Presents` at every key. Here `ECR2` at the aligned representative, `realize_tempered`, `connectedValue_tempered` and `Swap.realize_old` give the hypothesis of `EndoscopicAubert` for the three old virtual packets. Its conclusion is the required equality, after `AubertFamily.sideSum_eq` rewrites the two factor values `sideSum` as realized old virtual packets.
