# Compact support descent along an equivariant finite étale kernel torsor

`etaleTransfer` proves `EtaleTransferStatement`, the finite étale comparison
used in the change of lattices in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Proposition 8.1.13. Write $g$ for the base change of $r:Y'\to Y$ to
$\bar k$, $h=f(\bar k)$ and $D=\ker h$. In degree $i$, denote the proper
pullback `geometricCompactMap` by $t=g^*$.

## Image and equivariance

Base change preserves finiteness, étaleness and surjectivity of $r$.
`EtaleTransferGeometry` gives finiteness of $D$ and shows that its translations
cover the kernel pair of $g$ on tests. Equivariance and the identity
translation law give $g\circ T_p=g$ for $p\in D$. The product formula for
translations supplies the composition law needed by the Galois trace.

Apply `EtaleTransfer.compactDescent` from `EtaleTransferCompact` to this
cover. The trace identities on compact supports give injectivity of $t$
and show that every $D$-fixed class lies in the image. Conversely, proper
pullback functoriality from `geometricCompact` applied to $g\circ T_p=g$
shows that every class in the image is fixed (`mapDeck`).

More generally, a commutative square $g\circ a=b\circ g$ of proper maps
gives $t b^*=a^*t$ by factoring the two pullbacks of the same composite
(`mapComm`). For translations take $a=T_p$ and $b=T_{h(p)}$ using
`translationComm`. For Frobenius take the base changes of the model
Frobenii, whose square commutes by `baseChangeModelFrobenius_comp_map`
with both auxiliary automorphisms equal to the identity. This proves all
four assertions of `invariants` in every degree.

## Inverse on character spaces

The geometric homomorphism $h$ is surjective by étale lifting over $\bar k$.
`EtaleTransfer.characters` from `EtaleTransferCharacter` combines this with
`invariants`. The character $\chi\circ h$ is trivial on $D$, so its vectors
descend. Equivariance, surjectivity of $h$ and injectivity of $t$ recover
every downstairs eigenvalue equation. The resulting inverse $e_i$ of the
restricted pullback satisfies $t(e_i v)=v$. When restricted Frobenius
operators are given, applying $t$ to both sides of the desired intertwining
identity reduces it to Frobenius equivariance on the ambient groups.
