# Supercuspidal support of a Jacquet constituent

This is a derived step in comparing the ordinary Jacquet calculation of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.3, with the support coefficients of the Bernstein–Zelevinsky derivative.

For an irreducible $Z$ in positive rank and any standard block shape, `support_induce_jacquet` proves that all irreducible constituents after normalized Jacquet and reinduction have the support of $Z$. Indeed, present $Z$ as a subquotient of an ordered supercuspidal induction. Its inducing Levi tensor is irreducible and quasicuspidal by `glCuspidalTensor`. The constituent containment `inductionJacquet_constituentSupport` puts each constituent back in the same induction. Uniqueness gives the equality of supports.

For positive $a,b$, `CutPair` records that the ordered exterior tensor of $X,Y$ occurs as a subquotient in the normalized $(a,b)$ Jacquet module of $Z$. If all three are irreducible, `CutPair.support` proves

$$s(Z)=s(X)+s(Y)$$

as multisets, with $s$ denoting supercuspidal support. The binary normalized product of $X,Y$ is nonzero and of finite length. Take one irreducible constituent. Inducing the given subquotient and using the binary product isomorphism places this constituent in the preceding reinduction. On the other hand `binaryProductConstituentSupport` computes its support as the sum.

Finally `supportDegree_eq_single` counts the members of a multiset by summing the coordinates of its degree. It identifies the singleton degree condition with equality to the singleton multiset. After cancellation of $s(X)$, `CutPair.lossPart_eq` therefore retains $[X]$ exactly when $s(Y)=\{\rho\}$, and gives zero otherwise. This is a computation on one pair of factors, with no semisimplicity assumption on the surrounding Jacquet module.
