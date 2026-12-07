# Holomorphy for an adjacent pair of discrete series blocks

`DiscreteSeriesAdjacentHolomorphyFor F S` concerns irreducible admissible
discrete series blocks `δ` in a block shape `B`. For each additive character
parameter `a : Fˣ` and each adjacent pair `i < j`, it asserts that the normalized
intertwining family for `Equiv.swap i j` is holomorphic at `s` when
\[
  -1 < \operatorname{Re}(s_i-s_j) < 1.
\]
The conclusion uses `IsNormalizedHolomorphicAt` for the whole induced family.
`DiscreteSeriesAdjacentHolomorphyStatement` conjoins the cases
`realParameterSystem` and `complexParameterSystem`.

The source is the specialization of Mœglin–Waldspurger's Lemma I.7 to two
singleton segments. Absorb the imaginary parts of the two inducing exponents into
unitary twists of the discrete series. The two real segments are then
\([\operatorname{Re}s_i,\operatorname{Re}s_i]\) and
\([\operatorname{Re}s_j,\operatorname{Re}s_j]\). The inequalities in the linkage
criterion require their endpoints to differ in absolute value by at least
\(1+|t_i-t_j|\), where \(t_i,t_j\) are the discrete series parameters. The strip
therefore forces the segments to be unlinked. Lemma I.7 gives irreducibility of
their two-block induction, and Lemma I.5 (ii) gives regularity of the normalized
exchange. For adjacent blocks in a larger induction, the corresponding
exchange is induced in stages from the two-block exchange. Its normalization
involves only the inverted pair.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. École Norm. Sup. (4) 22 (1989), 605–674, Lemma I.5 (ii), printed
p. 613, and Lemma I.7 and the preceding definition of linkage, printed p. 624.
[Numdam edition](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)
