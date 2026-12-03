# Complex points detect isomorphisms of étale sheaves

Let \(X\) be locally of finite type over \(\mathbf C\).
`complexEtalePoints X` consists of the étale points associated to the
complex points of \(X\). `isConservative_complexEtalePoints` shows that
their stalk functors jointly reflect isomorphisms.

For an étale object \(U\), the union of the images of the arrows of a
sieve is open. If the images contain every closed point of \(U\), the
closed complement is empty by the Jacobson property. Thus the arrows
jointly cover \(U\). Every closed point of \(U\) is the image of a
\(\mathbf C\)-point because \(U\) is locally of finite type over the
algebraically closed field \(\mathbf C\). Its image in \(X(\mathbf C)\)
defines a geometric point of the étale site at which this lift lies in
the fiber of \(U\). Joint surjectivity on these fibers therefore gives
coverage of all the closed points. Mathlib's conservativity criterion
for points of a site gives the result. In module sheaves this also
detects zero objects, by testing equality of the identity and the zero
endomorphism on the stalks.

This explains why the complex points used in the étale-local effacement
argument detect vanishing on the small étale site. See J. S. Milne,
*Étale Cohomology* (1980), III §3, Lemma 3.15, printed pp. 118–119
(PDF pp. 132–133, `milne-1980-etale-cohomology`).
