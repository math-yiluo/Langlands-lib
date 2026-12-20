# The translated diagram and its paired product coordinates

This construction uses the identifications in AGIKMS, Theorem 6.5.1,
Steps 4 and 5 (pp. 114–118), with the product action from Lemma 6.3.1
(pp. 106–107). It connects the compact series on the subgroup Levi to
the inducing representations written on product groups.

A `WeylDiagram` uses the actual Weyl translates of the sorted and maximal
series on the right. The two operators are given before identification.
At zero, `identify` takes the induced extensions at the top and at the
maximal parabolic, together with the given middle identification.

Let $L$ denote the change of Levi coordinates and $A$ the operator in
product coordinates. The normalized operator on the compact series is
$L_{\rm target}^{-1} A_{\rm norm} L_{\rm source}$. The extension is
induced from the pullback of $A_{\rm ext}$. Its value at every group
element, in product coordinates, is $A_{\rm ext}$ applied to the
translated section at that element. This formula holds for arbitrary
translated sections. Composing gives the formula for the self-map, and
bijectivity of both changes of coordinates transports injectivity of the
normalized part in either direction.

`WeylDiagram.pairedModels` uses the equality of the maximal normalized
map at zero with this transported normalized part. It requires `Slices`,
which give the two quotients on values as $q_{\rm GL}\otimes q_0$ and
intertwine the middle identification with the standard GL extension
tensored with the identity. The source and target evaluation formulas
turn the slice identities into the two section identities in `PairedModels`.
The extension identity follows by extensionality at each group element.

At the top, the analogous equality of normalized parts gives
`WeylDiagram.top` for the operator of the sorted decomposition.
`Column.change` retains the two intermediate inductions and changes the
source and image by equivariant isomorphisms. In the vertical composite,
the inverse change of image cancels with the forward change.
These constructions leave the choices of coordinates, the identification
of the normalized parts, and the induction-in-stages slices as hypotheses.
