# Ranks of the endoscopic factors on the outer component

`Langlands.Endoscopy.Outer.OddFactorsStatement` is a proposition about an
ordered transfer choice `D.choice x s` in a packet table `B`. This file states
the proposition without proving it. The source is even orthogonal, `B.Presents x`
identifies the block description of the parameter, and the parameter is
tempered. The representative $s$ lies outside the kernel of the determinant
on the component group before taking the central quotient.

Write $p,q$ for the positive and negative keys, in that order. The assertion
identifies their groups as $\mathrm{Sp}_{2a},\mathrm{Sp}_{2b}$ for some
$a,b\ge 0$. The corresponding submultisets before twisting have standard
dimensions $2a+1,2b+1$. Thus the source has standard degree $2(a+b+1)$,
and both keys are strictly smaller in `Index.Smaller`. Rank zero is allowed.
The statement gives the symplectic kinds also on the actual factors of
`D.E x s`. On the source and both factors it gives the zero Arthur element
in additive notation. For each factor it concludes temperedness of the key
under the additional presentation hypothesis for that key.

The mathematical reason for the ranks is that the negative submultiset
has odd dimension by the determinant assumption. Its complement in even
degree is also odd. A character twist preserves dimension and Arthur length,
and both keys have the source's extension tag. Among the indices over this
tag only the symplectic groups have odd standard degree. The block lengths
on the Arthur side are all one by temperedness and the presentation at $x$.
These deductions require no character identity or assumption about a
nonzero class in a central quotient.

The formulation derives from the block and endoscopic conventions of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§§1.5–1.6, pp. 19–22. The packet table and its order by standard degree
are internal to the Library. The citation is `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
