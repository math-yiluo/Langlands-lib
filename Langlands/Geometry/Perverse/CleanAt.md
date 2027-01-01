# Local dualizability near the puncture

For $p:Y\to X$, a subset $Z$ of $Y$ and a complex $A$ on $Y$, `CleanAt`
asks for a smooth locally closed test scheme through a specified point of $X$.
On its fibre product with $Y$, the pullback of $A$ must be dualizable on an
open containing the inverse image of $Z$.

`CleanAt.pullback` preserves this condition under étale change of the base
and shrinking the prescribed subset of the new total space inside the inverse
image of $Z$. The immersed test scheme pulls back to an immersion through the
new point and remains smooth because its map to the old test scheme is étale.
The open is pulled back along the induced map of the two fibre products.
`pullNear` compares the two restrictions by functoriality and uses monoidality
to transport dualizability.

`smooth_cancel_etale` recovers smoothness of $s$ from smoothness of $f s$
when $f$ is étale. Its graph in the base change of $f$ is a section of an
étale map, hence étale. Its composite with the smooth second projection is $s$.
