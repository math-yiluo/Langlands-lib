# Restriction of equivariant families in a common frame

In the proof of Proposition 2.5.1 of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, pp. 37–38, both quotients use a common torsor and the
same split Cartan. `IsFramedTransfer` isolates two properties of this
presentation for a root subdatum $H$ of $G$ on the same lattices.

* In charts from any common frame, $\nu$ is induced by the inclusion of
  the $G$-invariants into the $H$-invariants.
* Each label for the $H$ action has a label for the $G$ action with the
  same torsor translation and the same action on characters. This allows
  the ambient label to involve a Weyl correction. Only the existence of
  matching labels is required.

`cover_transfer` proves that the split quotient maps commute with this
inclusion. Thus `Frame.transfer` keeps the frame and Cartan point and
changes the parameter to its image under $\nu$. It intertwines moves by
matching labels since the Cartan map is determined by the character map.
For pure Weyl moves one can use the Weyl inclusion.

`transferFamilies` precomposes values with `Frame.transfer`. This
preserves naturality because restriction of tests keeps the same pair of
pulled back coordinates. Equivariance follows by choosing a matching
label for each move. For every root of $H$ there is a root of $G$ with
the same root and coroot, hence with the same reflection. If the former
reflection fixes a geometric frame, the latter fixes its transfer, so
the root character still evaluates to one. This gives the homomorphism
`transferRootFamilies` on the subgroups of `CameralFamily`.
