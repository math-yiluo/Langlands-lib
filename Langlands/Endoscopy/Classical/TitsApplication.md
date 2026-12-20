# Pinned products on standard p-adic Levis

`Langlands.Endoscopy.ClassicalTits.ApplicationStatement` states the product
law for every triple of standard parabolics over a p-adic field in the
split symplectic and odd special orthogonal groups, and in the quasi-split
unitary groups of either parity for a quadratic extension. It uses the
actual matrix models and the levels of `TitsSplitBC` and `TitsUnitary`.
No geometric or product identity is assumed.

## The representatives

In a frame $A$, `A.Pinned L M D E a g` specifies the representative $g$
of an action $a$ between two levels. It requires the matrix $N(a)$ of
`TitsMatrix` and transport of the connected Levi and its upper triangular
and diagonal pair as in `TitsBased`. It gives the connected component of $g$
and requires that transport of the full Levis be equivalent to
`L.FullRelative M a`. It also gives a reduced expression for the connected
part and requires that **every** such expression give the matrix of $g$
by the pinned simple factors of `TitsPinning` and the right component
factor. In type D the latter is the specified middle swap for the outer
component. In the groups of `ApplicationStatement` it is always the identity.
The matrix intertwines all diagonal cocharacters over the splitting field
with their transforms under $a$.

These conditions express the choice of $w_T$ and of its lift in AGIKMS
§1.7, pp. 23–24, using the root vectors of A.3, pp. 140–142. Their joint use
is justified by faithfulness of the matrix coordinates. Representatives
with the same prescribed matrix in the transport and Borel pair descriptions
must agree.

## The central factor

`Frame.Path` takes allowed relative actions $a,b$ in that order. It requires
actual pinned representatives $g,f,j$ for $a,b,ba$ and an integral
cocharacter $x$ of the split center of the connected source Levi satisfying
$$
x=\operatorname{defect}(k,a,b)
 =\sum_{\alpha>0,\ a\alpha<0,\ ba\alpha>0}\alpha^\vee .
$$
The second indexing uses `returning k.dual` and `counterpart` of
`TitsCompatibility`. For the map $c$ on rational units representing $x$
in the source Levi, the assertion gives
$$
fg=j\,c(-1),\qquad c(-1)\in Z(M_D),\qquad c(-1)^2=1.
$$
Here $M_D$ is the whole source Levi. This is AGIKMS Lemma 1.7.1 with
the factor of A.6, p. 153, in source coordinates. Conjugating this factor
by $j$ puts it on the left as in Langlands–Shelstad, *On the definition of
transfer factors*, Lemma 2.1.A, pp. 8–9 of the retained PDF.

When both steps transport the full Levis, `Frame.Path` also requires three
`GenericIntertwining.Lift` objects with these representatives and a
`LiftProduct` $p$ for them. Its convention is $j=fg\,p.z$, so the formula
is $p.z^{-1}=c(-1)$ and $p.z^2=1$. For the two families in
`ApplicationStatement` every relative step meets this full-Levi condition
because all three levels have `extended = false`.
