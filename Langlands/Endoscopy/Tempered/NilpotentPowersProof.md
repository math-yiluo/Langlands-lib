# Reading off a nilpotent chain

`Langlands.Endoscopy.Tempered.nilpotentPowers` proves
`NilpotentPowersStatement`.

First suppose $f^{n+1}x=0$ and $f^nx\ne 0$ for a linear endomorphism
$f$. Induct on $n$ to show that $x,fx,\ldots,f^nx$ are independent.
The initial case uses just $x\ne0$. At a successor step the tail is
independent by induction on the chain starting at $fx$. Its span lies in
$\ker f^n$, which excludes $x$.

For the rank bound choose $x$ on which $X^n$ is nonzero. The tail of the
chain for the action on columns spans a space of dimension $n$ inside
the image of $X$. For independence of the matrix powers use the chain for
left multiplication by $X$ starting at the identity matrix.

Finally multiply a relation among $Z$ and the odd powers on the right by
$X$. Since $ZX=cI$, the resulting relation is among $I,X^2,\ldots,X^{2m}$,
a subfamily of the independent powers. This forces every coefficient of
an odd power in the original relation to vanish. The remaining coefficient
vanishes because $Z\ne0$, even if $c=0$.
