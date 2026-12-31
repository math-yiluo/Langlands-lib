# A product criterion for unramified intertwining families

`UnramifiedProductCriterionStatement` is a sufficient condition for
`HasUnramifiedProducts`. It concerns the additive splitting of the
unnormalized operators used in the p-adic argument for AGIKMS,
arXiv:2410.13504v3, Proposition 1.7.2 and Appendix A.6, pp. 151–156.
This is a derived criterion. It does not treat the archimedean case or
compare the normalizing factors.

Let $G$ be a locally compact nonarchimedean group with a family `std` of
parabolic decompositions. Assume that every standard parabolic subgroup
is closed and its Levi projection is continuous. Fix a standard index $i$
with closed Levi $M$ and suppose that $S=$ `parabolicsWithLevi std M` is
finite. This set uses conjugates of the standard decompositions with
Levi $M$. Write $d$ for `chamberDistance std M`. Take a smooth complex
representation $\pi$ of $M$, a continuous homomorphism $H:M\to\mathbb Z^n$
(written multiplicatively in Lean), and $q\in\mathbb R$. Use the twists
`unramifiedTwist π H q s` for $s\in\mathbb C^n$.

The conclusion quantifies over all the following data.

* A compact open subgroup $K$ with $G=P K$ for every $P\in S$.
* Borel measures $\mu_{P,Q}$ on $(N_P\cap N_Q)\backslash N_Q$, nonzero,
  finite on compact sets and right $N_Q$-invariant for $P,Q\in S$.
  Assume `LeviParabolic.MeasuresCompatibleOn` for $S,d$. Diagonal mass
  is one, and on distance-additive triples the direct integral equals
  the iterated integral on continuous nonnegative extended-real tests
  invariant on the left by the source radical.
* Same-Levi intertwining families $J_s(P,Q)$ for the twists, meromorphic
  in the compact picture on $S$. For each pair, one entire denominator
  that is nonzero somewhere clears the image of every flat section to a
  finite sum of flat sections with entire coefficients where the denominator
  is nonzero. Assume also `SameLeviFamily.RealizesOn`. Each pair admits a
  nonempty open parameter set where its operator realizes its integral on
  all sections at all group elements.

There is a single dense open set of parameters where $J_s(P,P)$ is the
identity for all $P\in S$ and
\[
 J_s(P,R)=J_s(Q,R)\circ J_s(P,Q)
 \qquad(d(P,R)=d(P,Q)+d(Q,R),\ P,Q,R\in S).
\]

The individual realization sets need not be assumed to intersect. The
point of the criterion is that absolute convergence for one scalar test
can suffice at a parameter where the operator is regular. The scalar
integral can be compared with an entire numerator along a segment from
an interior convergence point to an integrable endpoint. This allows
one to use the inner integrals furnished almost everywhere by integration
in stages on the direct pair's realization set. The statement assumes
both the meromorphic families and the measure compatibility, and makes
no assertion of their existence.
