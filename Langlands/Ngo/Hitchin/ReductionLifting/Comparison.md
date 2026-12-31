# Comparing two lifted cocycles

This is the double-overlap analogue of `Cover.correct`. For left torsors, a change of frames $x$ intertwines the transitions $g,h$ if
$$
x(u)h(u,v)=g(u,v)x(v).
$$
Suppose that a preliminary map $e$ satisfies this identity modulo the square-zero ideal and that its image under $i$ satisfies the identity everywhere for the image cocycles. `Cover.compare` corrects $e$ while preserving both its reduction and its image.

As in `Transitions`, the product of the two smooth groups records the desired identity together with the condition $i(x(u))=i(e(u))$. After base change to the cover a new index $c$ gives a solution
$$
x(u)=g(u,c)e(c)h(u,c)^{-1}.
$$
The two cocycle identities give the intertwining equation, and the preliminary identities give the required reduction and image. `Operation.solve` descends solvability. Evaluating the second component on the diagonal recovers the image condition.
