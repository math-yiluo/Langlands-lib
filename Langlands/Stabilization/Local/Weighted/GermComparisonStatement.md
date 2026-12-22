# Reducing equality and stability to the top germ

`GermComparisonLaws` formulates the two lemmas of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.8 and II.2.9 (pp. 271–273), with the vanishing implications used in II.2.10 (pp. 273–274). This is the case of a proper Levi space. All functionals are expressed in the fixed measure coordinates of `WeightedGerm`.

Take finite source and target centers `C` and `U`, a representative $u_0$ of the source ordinary germ, and the restricted filter $F$ of `GermComparison`. Assume the target local test space is finite-dimensional. The input expansion reads, test by test near `C` in `D`,

$$I(\gamma)=g(\gamma)+I(u_0(\gamma))+P(\gamma).$$

Here $I$ is the integral under consideration, $g$ takes values in the geometric dual supported at `U`, and $P$ sums the terms for Levi spaces strictly between the source and target. The terms at the two ends have been separated as in II.2.8(1) and II.2.9(1).

* **Equality.** Apply this expansion to both the invariant and endoscopic integrals. Assume their intermediate sums agree eventually, as supplied by induction in II.2.8, and that the integrals agree on `D`. If $u_0$ gives arbitrarily close lifts in `D` of all distributions at `C`, equality of the integrals at `C` is equivalent to equality of the two top germs on $F$.
* **Stability.** Use the stable weighted integral for $I$, with rows `s` at the source and `t` at the target. Suppose the source local test space is finite-dimensional, `D` consists of stable distributions, $P$ is eventually stable as supplied by induction, and $I$ is stable on `D`. Require lifts only for stable distributions at `C`. Stability of $I$ on that subspace is equivalent to eventual stability of $g$ on $F$.

In each case, if the relevant top germs vanish on $F$, the assertion at the center follows. In II.2.10, MW take `D` to have strongly regular support and obtain the vanishing at an equisingular center from II.2.3(1), II.2.6(8) and II.2.4(2). The linear reductions here take the expansions, lifts and inductive assertions as hypotheses. They apply with any fixed system of functions $B$ for which those hypotheses hold.
