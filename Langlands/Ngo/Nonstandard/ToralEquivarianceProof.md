# Equivariance of the Cartan and characteristic spaces

`Langlands.Ngo.Nonstandard.toralEquivariance` proves
[`ToralEquivarianceStatement`](ToralEquivariance.md). This is the split
equivariance needed for the common outer twist in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §1.12.5 and Lemma 1.12.6, pp. 24–25
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The result concerns the two given comparisons over $\operatorname{Spec}R$,
before descent. The coefficient ring and the character lattices lie in the
same universe.

## Passing to inverses

Let $F=\psi^*$ be rational character pullback from $B$ to $A$. Extend the
weight equivalences of $a,b$ to rational linear equivalences $U,V$.
The hypothesis `CompatibleSquare` reads $U F=F V$. Evaluating this identity
at $V^{-1}x$ gives $U(F(V^{-1}x))=F x$, so
$$
 U^{-1}(F x)=F(V^{-1}x).
$$
This proves `compatibleSquare_inv`. Now apply
[`toralTransportComparison`](ToralTransportComparisonProof.md) to $a^{-1}$
and $b^{-1}$, using the unit hypothesis on the second index and the same
comparisons $t,c$. The resulting identities concern exactly the pullbacks
of the [left scheme actions](../ToralTransport.md).

## Reversing the squares

For an $R$-algebra isomorphism $e:T\to S$ and endomorphisms $p$ of $S$ and
$q$ of $T$, `algSpec_square` turns the pointwise equality $p(e x)=e(q x)$
into an equality of composites in `CommAlgCat R`. Taking opposite morphisms
and applying `algSpec` gives
$$
 \operatorname{Spec}(e)\circ\operatorname{Spec}(p)
 =\operatorname{Spec}(q)\circ\operatorname{Spec}(e)
$$
over $\operatorname{Spec}R$, by functoriality.

For $e=t$, `toralSpaceTransport_hom` identifies the maps on the two Cartan
spaces with the spectra of transport by $a^{-1}$ and $b^{-1}$. This yields
$\tau\circ a=b\circ\tau$ for $\tau=$ `cartanIso`. For $e=c$ on Weyl
invariants, `toralBaseTransport_hom` gives the same identification on the
characteristic spaces and hence $\nu\circ a=b\circ\nu$ for
$\nu=$ `characteristicIso`.
