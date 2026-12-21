# A regular comparison on the identity component

The single-piece situation here is motivated by the argument of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, Theorem B.2.3(5), Proposition B.3.2(2a) and the remark after Corollary B.3.3, pp. 159–161. In (2a) the parabolic is disconnected and the residual representation restricts irreducibly. The full induction then restricts to one induction on the identity component. The paper compares the two normalized operators there. The argument below applies regular specialization instead to a connected comparison and its conjugate by the outside involutions. It is a derived criterion requiring regularity of these maps.

## The sign at the special parameter

Let $K$ be an index-two subgroup of $G$ with outside involution $e$. On two fixed complex vector spaces let $\tau_z,\rho_z$ be families of full-group representations. `ComponentFamily` asks for a family $c_z$ of intertwiners on $K$ near zero, specializing to the specified $c$, and weak continuity at zero of both $c_z$ and
\[
b_z=\rho_z(e)c_z\tau_z(e).
\]
Tests are against all vectors and algebraic linear forms. For `ofFixed`, when both outside operators are constant near zero in the chosen models, continuity for $b_z$ follows by changing the vector and precomposing the test form. The two restrictions must be simultaneously irreducible at parameters accumulating at zero. The source space has at most countable dimension.

`conjugate` uses $eKe=K$ and $e^2=1$ to show that $b_z$ also intertwines the restrictions. For $c\ne 0$, `regularSpecialization` gives $b_0=d c$. Thus $c\tau_0(e)=d\rho_0(e)c$. Applying this twice gives $d^2=1$. The result `outside` allows either sign and also covers $c=0$. In particular the sign is common across the special fibre even if the fibre is reducible. `outside_of_test` detects the positive sign from equality on one vector $x$ with $cx\ne 0$, since an opposite sign there would imply $2\rho_0(e)cx=0$.

## Endomorphisms of the induction

For `L : M.TerminalComparison hs F`, `L.Specialization D` takes the source at zero to be the full image under $F$ of the tempered induction and the target to be the other induction. The specified $c$ is `L.comparison`, using exactly `M.ι`. In the signed terminal model of §§B.4–B.5 the source action includes the permutation of the orientation lines. Assume that the image of `M.restrict` contains $K$. By `signed_of_regular`, $c$ gives a full-group equivalence with target $\chi\otimes\rho_0$ for $\chi$ trivial or the quotient character. `fullEndomorphisms_of_regular` uses the naturality in `TerminalComparison` and cancels this common twist, obtaining `M.FullEndomorphisms` under closure of `M.Q` under retracts.

There is no bound on the root rank or restriction on the orientation sign in this argument. The construction of the connected isomorphism, its regular deformation and the generic irreducibility are inputs. In particular the hypotheses on the deformation do not follow formally from the comparison of the normalized intertwining operators. The cancellation for endomorphisms alone does not select a full-group representative for a dual label.
