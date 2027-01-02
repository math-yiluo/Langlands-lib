# Howe finiteness for limits along central shifts

This statement connects Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), III.2 and III.3(a), p. 49, with IV.1, p. 54. It isolates the deduction from convergence of the **sum** in III.2 and the integral case of Howe finiteness. The coefficients can be arbitrary complex numbers depending on the shift and on the term.

Fix a Levi inclusion $M\to G$ over a nonarchimedean local field of characteristic zero and a family $X_i$ in $\mathfrak m$ with representatives in a common compact set modulo $M(F)$. Let $B$ be a compact neighborhood of zero in $\mathfrak m$. `ShiftIndex` consists of pairs $k=(i,z)$ with $z$ in the span of the central cocharacter differentials and in $B$, satisfying `GoodShift`. This requires that the rational stabilizer and the Lie centralizer of the image of $X_i+z$ in $G$ be exactly the images of the corresponding centralizers at $X_i$ in $M$. `shiftFilter` fixes the index $i$ and takes $z$ to zero through these pairs. `ShiftedHoweStatement` asserts that each such filter is nontrivial.

For a finite collection of terms, each inclusion of $M$ into $G$ through a larger Levi $H_j$ must agree with the fixed one. Use Arthur heights for $G$ relative to $H_j$ and the same orbit measure in $G$ at each shifted point $Z_k$ for every term. `InFaceSystem` means that the family for this term appears at one member of a system as in `EquisingularHoweStatement`. Its single constructor requires unit base origins, Jordan data, and compatible points, stabilizers and measures on all proper faces. Stabilizer containment in the weight Levi is required at every other member. At the chosen member it follows from `GoodShift` and the factorization through $H_j$. The argument uses the differential of $M\to H_j$ to give the shifted family in $\mathfrak h_j$.

Suppose that for each $i$ and each Schwartz–Bruhat test $f$ the sum
\[
  \sum_j c(k,j) J^G_{H_j}(Z_k,f)
\]
has a limit along `shiftFilter` at $i$. The statement gives absolute convergence of the individual shifted integrals and says that the limits define complex linear functionals with `OrbitNeighborhoodSupport` at the images of the $X_i$. In particular the functional vanishes on tests vanishing on the saturation of some neighborhood of the point. Their restrictions to tests invariant by any fixed open additive subgroup span a finite-dimensional space.

Indeed, the shifts are fixed by $M(F)$, so adding them to compact representatives preserves compactness modulo each larger Levi. The integral case of Howe finiteness controls the finitely many families of approximating rows. `LimitHoweStatement` explains why this control passes to the limit. This deduction leaves the choice of Arthur's coefficients and the proof of pointwise convergence as separate matters.
