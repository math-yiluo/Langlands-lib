# Simultaneous comparison of split germs

Arthur, *A stable trace formula I. General expansions*, §6, p. 87,
reduces compound forms to simple ones by splitting and descent in
Proposition 6.1 and also uses germ expansions to pass to regular classes
in Proposition 6.2. The comparison of singular evaluations by local test
representatives in *A stable trace formula III*, §3, pp. 36–38, motivates
the following algebraic step for a finite set of places.

Fix orbital test spaces \(A_v\), filters \(L_v\) at the classes of
interest, and detecting sets \(R_v\). Detection means that a test vanishing
on \(R_v\) near the class vanishes throughout some neighborhood of the
class. Take finitely many split representatives \(f_{k,v}\) and complex
coefficients \(d_k\). The function `compoundEvaluation` is
\[
 P(\delta)=\sum_k d_k\prod_v\delta_v(f_{k,v}).
\]

`CompoundGermDescentStatement` asserts the equivalence of two conditions.

* On a neighborhood in the product filter, \(P\) vanishes on all tuples
  of regular evaluations with every index in its \(R_v\).
* It vanishes on every tuple of distributions annihilating the respective
  spaces of tests with zero germ.

The latter condition also implies vanishing on a full product neighborhood
without restricting the indices to \(R_v\). Thus a difference of two
finite split expressions can be tested on the product of detecting sets.
The local quotients may be infinite dimensional. In particular a radial
derivative is covered whenever it annihilates tests with zero germ.

This is a derived criterion. Its inputs include the split representatives
and detection. It does not construct the weighted expansions, identify
their splitting coefficients, or establish the relevance conditions of
Proposition 6.2.
