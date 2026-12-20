# A determinant criterion for the two character conventions

This specializes the calculation of `ShahidiCoefficient` to the extension constants of `ExtensionLambda` in the nonarchimedean setting. The motivating formulas are those of AGIKMS, arXiv:2410.13504v3, §1.7, pp. 24–25 and §2.6, (S1′), (S2′) and Remark 2.6.1 on pp. 51–52. The reduction to base fields below is a consequence of these conventions and the epsilon scaling law.

Fix the working ground field $E$ inside a common closure, a reciprocity family and a system of epsilon values satisfying `IsSystem`. Supply a character $\psi$ of $E$, a self-dual measure and self-dual measures for all its trace pullbacks. The labels `InversionField F E` are extensions $L$ containing $E$. `constants` and `conjugate` evaluate $\lambda(L/E)$ using respectively $\psi$ and $\bar\psi$ with the same underlying measures.

For a Weil lift $w$ of $-1$, write $\delta_L$ for the determinant of the induced trivial line evaluated at $w$. By `extensionLambda.opposite` and `Inductive.systemInductionCorrection`, conjugation multiplies each constant by $\delta_L$. Applying `epsilon_neg` twice to that representation and cancelling the original epsilon unit gives $\delta_L^2=1$. In particular the sign for the rank-one unitary cover with base $K$ and quadratic top $L$ is

$$
  \delta_L^2 \delta_K^{-1}=\delta_K.
$$

`weyl_sign` therefore retains one base sign per root, including multiplicities. `weyl_conjugate` gives the change of the entire Weyl constant. Cancelling the original Weyl unit gives `baseSign_independent` for two lifts of $-1$.

With the conjugate gamma functions and the Shahidi lift held fixed, `mixed_iff` deduces from (S1′) on a test with frequently nonzero source germ that (S2′) holds on that test if and only if this product of base signs equals one. The list of rank-one fields and the (S1′) germ are inputs. The calculation neither constructs the root fields of a group nor prescribes that all base signs be trivial.
