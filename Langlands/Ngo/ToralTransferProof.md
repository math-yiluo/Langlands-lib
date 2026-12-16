# Finiteness and the signed resultant for split transfer

`Langlands.Ngo.toralTransferFinite` proves
[`ToralTransferStatement`](ToralTransfer.md). Let $R$ be a Noetherian commutative
ring and $X$ a finite free character lattice. The root data $G,H$ have the same
pairing on $X,Y$ and finite root sets. Each root and coroot pair of $H$ occurs
in $G$. Assume $G$ is reduced with finite Weyl group. Write

$$
A=\operatorname{Sym}_R(R\otimes_{\mathbb Z}X),\qquad B_P=A^{W_P}.
$$

## Inclusion and finiteness

By [`complementaryRoots`](ComplementaryRootsProof.md), each $w\in W_H$ acts
on $X$ as some $v\in W_G$. Their actions on $A$ agree on each linear form
$d x=\texttt{toralLinear}\ R\ x$ by `toralAction_linear`, hence on all of $A$
by `toralAlgHom_ext`. This gives $B_G\subseteq B_H$.

Extending a finite integral basis of $X$ to $R$ identifies $A$ with a polynomial
ring in finitely many variables, so $A$ is of finite type over $R$.
By [`toralCoverFinite`](ToralQuotientProof.md), $A$ is a finite $B_G$-module.
The private lemma `finite_inclusion_of_finite_ambient` applies Artin–Tate
(`fg_of_fg_of_fg`) to $R\to B_G\hookrightarrow A$. Thus $B_G$ is of finite
type over $R$ and is Noetherian. The map $B_H\hookrightarrow A$ is injective
and $B_G$-linear for the scalar action given by $B_G\hookrightarrow B_H$.
Consequently `Module.Finite.of_injective` makes $B_H$ finite over $B_G$.

`IsFinite.SpecMap_iff` gives finiteness of the underlying scheme morphism
$\nu\colon\operatorname{Spec}B_H\to\operatorname{Spec}B_G$. The composite
$B_G\hookrightarrow B_H\hookrightarrow A$ is the original inclusion. Applying
`algSpec` to the opposite maps gives $\nu\circ\pi_H=\pi_G$ over
$\operatorname{Spec}R$.

## The chosen product

Fix any set $S$ containing one root from each complementary opposite pair and
no other roots. The map $x\mapsto d x$ is additive by bilinearity of the tensor
product and linearity of the inclusion into the symmetric algebra. Applying
`complementaryRoots` to this map and distributing the Weyl action over the
product shows that $r=\prod_{x\in S}d x$ belongs to $B_H$. The witness in Lean
has underlying value `toralResultantProduct R S` by definition.

To prove the identity in $B_H$, use injectivity of $B_H\hookrightarrow A$.
After `rootDiscriminant_val` expands both full products, the last equality of
`complementaryRoots` gives

$$
\nu^*D_G=D_H\,(-1)^{|S|}r^2.
$$

Each pair contributes $d x\,d(-x)=-(d x)^2$. This calculation needs no
cancellation or restriction on the characteristic.

## Source and scope

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Publ. Math. IHÉS **111** (2010), §1.9, printed pp. 18–19, constructs transfer
using actions on a common torus. §1.11.2, p. 22, uses finiteness of the transfer
map. Lemma 1.10.2, pp. 20–21, gives invariance of the complementary product.
The signed equality of functions above accounts for the multiplicity two in
the divisor formula of §1.10.3, p. 21. The proof treats the split invariant
rings. Twisting, étaleness and passage to divisors lie outside its scope.

The published PDF is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
