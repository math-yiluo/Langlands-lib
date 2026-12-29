# The chosen idèle coordinate of a local fundamental class

This is the local input to the finite comparison in Kaletha, *Global rigid
inner forms and multiplicities of discrete automorphic representations*
(2018), §3.3, Corollary 3.3.8. We use the full idèle version of Tate's
diagram in `TateCanonical`. Write $E$ for the level field, $Q$ for its
Galois group, $D_v$ for the finite local quotient, and $w$ for the lift of
$v$ selected by the place embeddings.

`readIdele` takes the $w$-coordinate and embeds $E_w^\times$ in
$\overline{F_v}^{\times}$. On principal idèles this gives the prescribed
embedding. At a finite place `finiteRestriction_apply` gives equivariance
for the local absolute Galois group. At an infinite place the completion
embedding into $\mathbf C$ may require complex conjugation to match the
chosen embedding of $E$. Make that choice and transport the map back along
`closureEquivComplex`. The local action fixes $w$ and becomes the identity
or complex conjugation on $\mathbf C$. Both sides of equivariance are then
continuous on the completion and agree on the dense copy of $E$.

Applying this homomorphism to `tateLocal` gives `localUnit`. Equivariance
transports the cocycle identity. `localUnit_inv` computes its invariant as
$1/|D_v|$ modulo $\mathbf Z$.

* At a finite place `finiteDecomposition` identifies $D_v$ with
  $\operatorname{Gal}(E_w/F_v)$. Reading the coordinate gives the inflation
  of `finiteFundamental`. The comparison `finiteInvariant_unitsTowerMap`
  identifies its invariant with the relative invariant, which is
  $1/[E_w:F_v]$ by `finiteFundamental_spec`.
* A trivial archimedean quotient gives the trivial cocycle. A nontrivial
  one has order two and the base place is real. The product of the values
  on the pair of conjugations and on the pair of identities is $-1$ by
  `tateInfinite_nontrivial`. The order-two obstruction rules out a
  coboundary, so the real invariant is $1/2$.

Finally `readIdele_support` tests a translate by $q\in Q$ of the local
factor set at $u$. Its idèle can differ from one only at the chosen lift
of $u$. A nonidentity value at $w$ forces equality of the underlying
places $u=v$, then forces $q$ to stabilize $w$. For finite places use the
range of the decomposition homomorphism. At infinity a nonidentity factor
already implies that the local quotient is nontrivial, so `infinite_range`
applies. In both cases $q$ belongs to the image of $D_v$.
