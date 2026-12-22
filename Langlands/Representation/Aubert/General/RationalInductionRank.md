# Uniform rank for standard induction

For a connected reductive group over a nonarchimedean local field,
`standardInductionSupport` chooses a standard Levi index \(I\) for
the normalized induction \(X=i_K^G B\) of an irreducible smooth
representation \(B\) of the Levi indexed by \(K\). It proves that
\(X\) belongs to the support category of \(I\) and that every
irreducible subquotient of \(X\) belongs to a cuspidal series of
rank \(|I|\). This supplies a common rank for the terminal comparison
in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix B.2.

The proof uses the following observation, formalized in
`induction_quotient_inductionJacquet`. Evaluation at the identity
makes \(X\) nonzero. Finite length gives a simple subrepresentation
\(W\) by the descending chain condition. First adjointness sends
its inclusion to a nonzero map \(r_K^G W\to B\). Irreducibility of
\(B\) makes this a surjection. Exactness of normalized induction
therefore gives a surjection
\[
                  i_K^G r_K^G W \longrightarrow X .
\]

Choose a cuspidal series \(I\) for \(W\). The support category of
\(I\) is stable under induction after Jacquet and under quotients.
Thus it contains \(X\). For each irreducible subquotient, choose a
cuspidal series \(J\). The association theorem gives an association
between \(I\) and \(J\), so their cardinalities agree. This last step
is `rank_of_rationalAubertSupport`. The argument does not require a
choice of cuspidal series for the inducing representation in the
Levi's own root coordinates.
