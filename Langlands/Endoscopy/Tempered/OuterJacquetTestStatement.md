# A test section for the outer Whittaker equation

In AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Theorem 1.8.1(1), p. 27, the exceptional equation compares a target Jacquet functional with the functional for a conjugate parabolic after left translation. To use this in Appendix D.2, pp. 181–182, one needs the normalization relative to right translation on the original induction. `OuterJacquetTestStatement` gives a derived comparison on test sections, allowing the two analytic continuations to use independent lines and compact models.

Write $\tau$ for the original inducing representation, $\sigma$ for the target, and $e:\tau\to\sigma$ for an equivalence preserving the nonzero Levi functional $\omega$. For the exceptional equation one takes the inverse of the paired extension. The two continued Jacquet functionals $\Lambda$ and $\Lambda'$ are for $\sigma$ and $\epsilon\tau$. The cells have conjugate long representatives and integration subgroups with matching Haar measures, and the conjugation preserves the Whittaker datum. Assume the closedness, open embedding, open character kernel and smoothness hypotheses displayed in the statement.

For $\rho=I_P(\tau)$ there is a section $f$ with

$$\Lambda(I_P(e)f)=\Lambda'(L(\epsilon)\rho(\epsilon)f)\ne 0.$$

If $P$ lies in the subgroup $H$ containing $U$ and the long representative and excluding $\epsilon$, then $\Lambda(I_P(e)\rho(\epsilon)f)=\Lambda'(L(\epsilon)f)=0$. No dimension bound is needed for these evaluations.

The construction is suggested by the integral defining the functional in §1.8. Use a small compact open subgroup of the integration domain on which the character is trivial and whose image lies in the second compact model. A section supported in the resulting piece of the open cell gives a constant integral along each line. Conjugation identifies the two volumes. In the subgroup case the two crossed evaluations see only points outside the support, so their continued integrals vanish.
