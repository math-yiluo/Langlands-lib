# Local tests at an equisingular point

`EquisingularTestLaws` is a measured induction step for Mœglin–Waldspurger, volume 1, II.1.7(4), pp. 198–199. It uses the height and centralizer conventions of II.1.2, pp. 185–186, and the invariant recursion of II.1.5–6, pp. 194–198.

Take the modified limits of the point family with its compatible measures and a presentation by the normalized orbital distributions $d_y$. For the member $G$ indexed by $g$, take the s-finite quotient measure on $M(F)\backslash G(F)$ compatible with the specified Haar measures. There is a realization of the proper spectral maps for which the following holds whenever the subtraction defining the invariant row descends to the test quotient.

Assume that the neutral ambient centralizer of the **single point** $p$ factors through the Levi. Use the following two compatibility conditions on the data at nearby points $y$.

* Each listed correction root of $A_{M_\eta}$ in $G_\eta$ has a root subgroup with a point outside the image of $M_\eta$ over the indicated algebraically closed field. Here $\eta$ is the semisimple part of $y$. The condition concerns roots before restriction to $A_{\tilde M}$. The abstract `ArthurCorrection` data alone allow arbitrary subgroups.
* A linear isometry onto the relative space at $p$ carries the height projection at $y$ to the height projection at $p$. Fixed projections give this with the identity. The indices of the two parabolic families may differ.

Assume that each proper term extends its lower compact row by finite height dependence, satisfies the height identity on nearby generators, and has local test representatives on these generators for each compact class. The spectral premises are `PaleyWienerRealizationStatement`, `WeightedCharacterPhiStatement` and `HeightCoordinatesStatement` from `WeightedPadic`. The pointwise premises from `TraceFormula.Local` are `EquisingularCriterionStatement`, `EquisingularSupportStatement`, `ArthurRegularityStatement` and `ArthurRecoveryStatement`.

Then there exists a complex linear map $T:I(\tilde G,\omega)\to I(\tilde M,\omega)$ of invariant test quotients. For each class $x$, a compact representative $f'$ of $Tx$ and an open neighborhood $V$ of $p$ satisfy

$$I_{\tilde M}^{\tilde G}(d_y,x)=O_y^{\tilde M}(f')\qquad(y\in V).$$

The orbital integral uses the given Levi centralizer measure at $y$. Moreover $I_{\tilde M}^{\tilde G}(\delta,x)=\delta(Tx)$ for every geometric distribution carried by a set whose closure lies in the union of the Levi orbits through $V$. This last conclusion uses the carrying-set presentation. The neighborhood can depend on $x$.
