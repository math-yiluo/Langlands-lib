# Stable top germs from a generating centralizer slice

`NoncentralStableGermSupportStatement` combines the stable expansion
with centralizer descent for the stable source in Arthur, *A stable
trace formula III*, §3, pp. 34–35, (3.5)–(3.6). The inputs reflect
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.2.4–5, pp. 264–267, III.4.3–4, pp. 362–363 and III.8.6,
pp. 421–422. This is a conditional implication over a nonarchimedean
local field of characteristic zero. The intended application is to
noncentral classes.

Use the following data for the stable rows \(S\) of the Levi inclusion
\(L\), the centres \(D,U\) and the system \(Z\).

* A `StableGermSlice` relates these data to the centralizer inclusion
  \(N\), rows \(C\) and centres \(A,B\). Its maps \(r,c\) on test
  quotients realize stable descent at the Levi and ambient levels.
  Assume `CoversNear` for the input slice, rational cuts at \(A\)
  and orbit representatives on its allowed fibres. In particular the
  regular stable rows near an allowed parameter must be covered up
  to nonzero scalar by slice rows from arbitrarily near the origin
  as specified by `CoversNear`.
* Assume the raw orbital expansion with top \(g\), lower recursion
  and the indicated splitting of the invariant proper terms. For
  the finite family of intermediate terms assume the local system
  induction hypothesis and the stated comparison data, target charts
  with lower and top maps \(T,h\), and `StableProperGermFibres`.
* Complete the transferred rows of \(h\) by the identity row of
  `StableGermSlice.rows` for the centralizer top map \(q\). Assume
  elliptic descent for this sum with the same split component
  criterion, `Reduction` and the proper term identities. This requires
  the smaller unipotent comparison in `Reduction`. When the ambient
  split components coincide, also assume `StableGermValues C A B q`.

The image of the centralizer stable equisingular filter under \(r^*\)
equals the full stable equisingular filter at \(D\). On the latter,
the integral \(S(Z)\) has the expansion with intermediate sum
\(\sum_l S_l(Z)\circ g_l\) and top \(s\) given by `stableWeighted`
for \(g,h\). The values of \(s\) eventually belong to the stable
distributions over \(U.c\).

Every top map \(s'\) with that expansion agrees eventually with \(s\)
and has the same support property. On the centralizer filter its
value at \(r^*x\) is eventually
\[
   s'(r^*x)=
   \begin{cases}
     |\ker(\mathrm{projection})|^{-1}c^*q(x)
       &\text{if the ambient split components agree},\\
     0 &\text{otherwise}.
   \end{cases}
\]
Here `projection` is the slice map on the fixed centre quotients.
Neither the existence of a covering slice nor the smaller comparisons
are deduced from the stable expansion.
