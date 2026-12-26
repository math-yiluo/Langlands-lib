# The automorphism relating two Fourier pairings

The module `Langlands.Endoscopy.LieKernel.ChangeAutomorphism` proves the first two
assertions of `KernelChangeStatement` (module `Langlands.Endoscopy.LieKernel.Change`):
two Fourier pairings $(\psi,B)$ and $(\psi',B')$ on the rational Lie algebra
$\mathfrak g$ are related by a unique linear automorphism $\tau$ with
$$
\psi'(B'(v,w))=\psi(B(v,\tau w))\qquad(v,w\in\mathfrak g),
$$
and every such $\tau$ commutes with the rational adjoint action. Here a `Pairing`
is a symmetric, nondegenerate bilinear form invariant under the rational adjoint
action, and $\psi,\psi'$ are nontrivial unitary additive characters of $F$.

## Separation

`ChangeAutomorphism.eq_of_character_pairing`. Let $B$ be a nondegenerate bilinear
form on an $F$-vector space $V$ and $\psi$ a nontrivial additive character. If
$\psi(B(w,u))=\psi(B(w,u'))$ for all $w$, then $u=u'$.

Proof: otherwise nondegeneracy gives $w$ with $s=B(w,u-u')\ne0$. Then
$\psi(B(y,u-u'))=1$ for all $y$, and taking $y=(t/s)w$ gives $\psi(t)=1$ for all
$t\in F$, contradicting nontriviality.

## Equivariance

`ChangeAutomorphism.pairing_change_smul`. If $\tau$ relates the two pairings, then
$\tau(g\cdot x)=g\cdot\tau x$ for every rational point $g$. Indeed, by invariance of
$B'$ and $B$,
$$
\psi(B(v,\tau(gx)))=\psi'(B'(g^{-1}v,x))=\psi(B(g^{-1}v,\tau x))=\psi(B(v,g\tau x))
$$
for all $v$, and separation for $B$ gives the claim.

## Existence and uniqueness

`ChangeAutomorphism.existsUnique_pairing_change`. Over a nonarchimedean local field
of characteristic zero any two nontrivial characters differ by a unit scaling:
there is $a\in F^\times$ with $\psi'(t)=\psi(at)$ (`exists_unit_scale_eq` applied to
`CharZeroLocalField.topologicalData F`). Let $B^\flat,B'^\flat:\mathfrak g\to
\mathfrak g^*$ be the isomorphisms given by the nondegenerate forms
(`LinearMap.BilinForm.toDual`), and put
$$
\tau=(B^\flat)^{-1}\circ a\circ B'^\flat .
$$
Then $B(v,\tau w)=a\,B'(w,v)$ for all $v,w$, so by the symmetry of both forms
$\psi(B(v,\tau w))=\psi(aB'(v,w))=\psi'(B'(v,w))$. If $\sigma$ also relates the
pairings, then $\psi(B(v,\sigma w))=\psi(B(v,\tau w))$ for all $v$, and separation
(applied with the symmetric form $B$) gives $\sigma w=\tau w$.
