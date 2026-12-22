# Regular points on a semisimple slice

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–12 and 14, forms the connected descendant using the semisimple
class in the quotient. The approximation by strongly regular classes in
§4, pp. 55–56 motivates the following local coordinates for comparing
orbital germs. The construction concerns a chosen realization of the
descendant on a tuple of components of a global group.

Let $q:G\to Q$ have central kernel, $x$ be a tuple in $Q$, and
$d:H\to G$ present the inverse image of the connected centralizer
at the given places. A `JordanSlice` chooses a semisimple lift $s$ of
$x$ and identifies the central torus of the coefficient data on $H$
with the kernel of $q$. The identification respects the two embeddings
after base change at each place in $S$ and carries the adelic character
on the kernel to that on $H$. It also requires the inclusion to send
the descendant height domain into the ambient height domain.

The map is $y\mapsto s d(y)$. It sends one to $s$ and projects to
$x q(d(y))$, by the homomorphism laws. Applying the local diagrams
on points proves `inclusion_center` for the product of local tori.

`RegularPoint` records a compatible orbital class containing a given
point and a complete regular stable class containing that orbit.
A `Sample` does this at both $y$ and $s d(y)$. Both points are strongly
regular modulo their central tori by the regularity field of those
stable classes. `atOne` pulls back the neighbourhood filter at one
in the descendant height domain along the projection to $y$. Thus an
eventual property must hold for **all** samples above each sufficiently
nearby point. The `Sampled` hypothesis requires regular points in every
neighbourhood and samples above every sufficiently nearby regular point.
Intersecting these two conditions proves `Sampled.neBot`. Existence of
such systems is a separate hypothesis.
