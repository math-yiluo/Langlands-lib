# Simple discriminant zeros away from prescribed jets

This is a generic point version of the transversality argument in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.7.1 and §8.6.6. It uses the full cameral discriminant. The statement concerns a sufficiently positive twist over a finite field and gives no explicit optimal degree bound.

## Arc test

`SimpleAt` asks for an arc in the geometric fibre centred at the point, and a line frame in which the global discriminant section on this arc has order strictly less than two. The test allows a nonzero constant term. It requires no formal coordinate or splitting of the outer torsor. `simpleAt_of_disc` supplies an arc of this kind when a disc defined over an intermediate field gives order less than two after extension. Its centre is computed by the compatibility of the power series constant term with scalar extension.

`RationalMarks` requires distinct marked points and simultaneous formal discs and charts over every algebraically closed intermediate field. The centres recover the marked points after scalar extension, and the truncated coefficients of the represented section lie in the intermediate field. For each descent of a point outside these marks, smoothness gives a formal coordinate there. If `SimpleAt` fails, the discriminant in a line frame on this disc has order at least two after extension. `discriminantChart` gives a squarefree equation with this order. Distinctness and avoidance descend by composing with the field map, so `RationalMarks.contact` produces multiple contact with the other jet blocks rational.

## Coheight and genericity

If the coordinate index has size $r$ equal to the rank, joint flat evaluation at the marks and one more point would give a lower bound $nrN+1$ on the coheight of a section failing this test, for $N\geq 2$. The lemma `simple_of_coheight` excludes that failure at coheight $nrN$.

`simpleThreshold` chooses a degree threshold for interpolation and joint flat evaluation, strictly above the number of prescribed coefficients. The generic point of the prescribed fibre has coheight exactly $nrN$ by `coheight_fiber` and `jetCost_eq`. Thus it avoids every affine parametrization with dimension deficit at least the twisting degree. Every geometric representative of this point passes the arc test outside any marks satisfying `RationalMarks`. The rationality of the marked jets under a particular representing isomorphism remains a hypothesis.

With zero marks, `unmarkedThreshold` uses the empty family of discs and jets of length two. It proves the test everywhere on the geometric curve for every point of coheight zero of a locally Noetherian representing scheme. It requires no choice of affine coordinates for the space of sections.
