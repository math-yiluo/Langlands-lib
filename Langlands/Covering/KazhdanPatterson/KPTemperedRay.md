# Tempered coefficients on weakly contracting rays

`Jacquet.weight_mul_norm_sq_le_one_of_tempered_cells` treats a smooth coefficient
with values $\mu^n\ell(x)$ on $Ka^nK$ and nonzero initial value. Suppose the
images of these cells in the full central quotient have measures $d^n$ times the
measure of the image of the compact open subgroup $K$. With a unitary central
character, the coefficient norm descends. For $p=2+\varepsilon$ the integral
of its $p$-th power bounds each cell contribution, which equals
$(d|\mu|^p)^n$ times a fixed positive number. Boundedness in $n$ gives
$d|\mu|^p\le 1$. Continuity as $\varepsilon$ decreases to zero gives
$d|\mu|^2\le 1$. This argument permits overlapping cells.

`Jacquet.norm_le_one_of_tempered_weakContraction` applies this estimate to a
central Levi element $z$ with a cofinal family of weak Iwahori contractions.
The hypotheses include unique opposite radical, Levi and radical factorization
on the big cell, containment of the full center in the Levi and a strict
contraction $b$ central in the Levi for each such compact open subgroup. Start
with an eigenvector of $z$ in the normalized Jacquet module on ordinary
coinvariants, and choose the level so its Levi intersection fixes the vector
in the ordinary action. Admissibility and strict contraction make this fixed
space finite dimensional. Inside the eigenspace of $z$, select an eigenvector
of $b$. The joint eigen-coefficient theorem gives an exact coefficient on the
powers of $z$ with the unnormalized eigenvalue. The volume formula
`measure_centralCell` and `norm_closedInverseHalfCharacter_sq` identify the
volume ratio with the squared norm of the inverse half modulus. This cancels
the normalization and gives the bound one on the normalized eigenvalue.

The proof combines the cell argument of `ProductLeviTemperedExponentNecessityProof`
with the contraction geometry of `IwahoriSquareIntegrableBound` for use in the
tempered summand assertion of Zou, *Local metaplectic correspondence and
applications*, Lemma 3.19.
