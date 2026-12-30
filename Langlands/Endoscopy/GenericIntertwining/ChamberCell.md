# Compact Jacquet tests for a common-Levi entry

Fix two parabolics $Q,R$ with the same Levi, the same line of inducing representations and the same compact model. Each `ChamberCell` supplies a continued Jacquet integral, a compact open window in its cell and a vector on which the inducing form is nonzero. It assumes smoothness after inflation at zero and multiplicity one there. `unit` constructs a `UnitEvaluation` from these data. The compact test equals the flat extension of its value at zero and evaluates to one on the whole domain of continuation, by `Window.test_one` and `FlatPicture.fiber_apply`.

## Two parameters

At a fixed parameter $z$ of convergence of the intertwining integral, `inner` reads the source window at $ug$, where $u$ represents a coset in $(N_Q\cap N_R)\backslash N_R$. The representative of the Weyl action here is the identity. The algebraic test is averaged over a compact open level fixing the value of every intertwined image at $g$. `inner_spec` uses `direct_realizes` and `integral_scalarRead` to prove integrability and evaluate this scalar integral for a smooth inducing representation.

At a target cell point write the argument of the induced section as $pk$ with $k$ compact. The outer integrand uses the inner integral at $k$, testing by the target inducing form composed with the normalized action of $p$ at a second parameter $t$. It includes the inverse Whittaker character. `outer_eq` uses flatness and covariance. Thus `iterated_spec` gives absolute convergence of the outer integral in the original target region and analytic continuation in $t$ using a flat extension of the image. Its value at $t=z$ is the target functional on the original image.

`Calculates` asks for a quotient $A/B$ giving the iterated integral on the target region, with analytic numerator and denominator on the target domain, $B(z)\ne0$ and $c A(z)=B(z)d$. By uniqueness of analytic continuation after multiplication by $B$, `compare` gives $c\,\Omega_{R,z}(J_{R|Q,z}f_z)=d$. Only the denominator at the diagonal is cancelled. In particular the two integration regions need not intersect. The quotient calculation and the realization of the common-Levi operator remain hypotheses.

This construction adapts `IteratedProbe` to the common-Levi formulation of the maximal reduction in AGIKMS v3 (arXiv:2410.13504), §§1.7–1.8, §§2.1–2.3 and Appendix A.6. It works before introducing the scalar normalizer.
