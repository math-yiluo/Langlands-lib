# The virtual image of an idempotent

`virtualIdempotent` proves `VirtualIdempotentStatement`. Write a nonzero
integral multiple $ax$ of the rational idempotent as an actual endomorphism
and factor it through its schematic image by a surjection followed by a
closed immersion $j$. Divide the surjection by $a$ in rational morphisms
to obtain $Q$. Then $j\circ Q=x$. A quasi-section of the surjection
and a quasi-retraction of $j$ become a section of $Q$ and a retraction of
$j$ after rescaling. Apply these to the two sides of $x^2=x$ to deduce
$Q\circ j=1$.

Since $ax$ commutes with virtual Frobenius, `virtualTwistImage` produces
an arithmetic identification of the image at the same period. Its
prime-local intertwining equation for $j$ passes to rational morphisms.
Substitute $j\circ Q$ into the commutation equation for $x$ and cancel
$j$ by its retraction $Q$ to obtain the other intertwining equation.
