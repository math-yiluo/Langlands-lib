# Transport of nearby stable geometric distributions

`StableSliceTransportStatement` concerns two germ centres over the same
nonarchimedean local field of characteristic zero. Write \(A\) for the
centre on the centralizer side, \(D\) for the ambient centre and \(s\)
for the slice map on parameters. Both sides have stable orbital rows.
Assume `StableCentralizerSlice` and a linear map \(c\) from the ambient
invariant test quotient to the centralizer quotient which realizes its
stable row equations. Thus on the fixed locus the stable row of \(cf\)
is the prescribed nonzero multiple of the corresponding ambient stable
row of \(f\). The locus contains all sufficiently near regular indices.

There is a neighbourhood \(U\) of the parameter of \(A\) such that for
**every** subset \(V\subseteq U\) and every stable distribution \(\delta\)
in the sum of the geometric spaces over \(V\), the transpose \(c^*\delta\)
is stable and belongs to the sum over \(s(V)\). Its value is the same
for every realization of those equations. The transpose tends from the
filter of nearby stable distributions at \(A\) to the analogous filter
at \(D\). Eventually on the first filter the ordinary Shalika projections
satisfy
\[
 c^* P_A(\delta)=P_D(c^*\delta).
\]

The stable descent problem comes from Moeglin and Waldspurger, *Stabilisation
de la formule des traces tordue*, I, III.4.3–4, pp. 362–363. The statement
derives a local support and projection criterion for the use of stable
germs as in Arthur, *A stable trace formula III*, §3, pp. 34, 38. It uses
stable equations directly. It neither identifies stable descent with
ordinary descent nor establishes the geometric row equations. Surjectivity
on the central fibre, treated under a coverage condition in
`StableCentralizerSliceStatement`, is unnecessary for this implication.
