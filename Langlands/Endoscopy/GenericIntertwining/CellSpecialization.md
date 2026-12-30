# Specialization on two compact Jacquet sections

`ChamberCell.specialize` tests the normalized value of a common-Levi family on one flat section. Let $a,b$ be the source and target chamber cells, $f_z$ the normalized window of $a$ and $L$ a normalized specialization with normalizer $r$. Suppose the unnormalized coefficient relation holds up to an analytic unit equal to one at zero. Write $c$ for its coefficient. Assume $c\alpha\to1$ on the punctured neighborhood and $\alpha\kappa/r=1$ there eventually, with $\kappa$ analytic at zero. Then

$$\kappa(0)\,\Omega_{b,0}(L f_0)=1.$$

Indeed the holomorphic representative of $L$ has analytic evaluations against the target chamber form on flat families by finite expansion. On a dense open set it equals the unnormalized operator scaled by $r^{-1}$. The scalar relation and cancellation there identify two limits. The source window has value one at zero. This argument does not require separate regularity of $c$ and $\alpha$.

## Endpoint tests

For the Weyl model let $g_0$ be the target chamber window at zero and let $L(w)g_0$ be its unscaled translation to the actual target (`Lift.translatedTest`). Given the scalar specialization above, `Lift.whittaker_iff_windows` proves

$$\Omega_w\circ R=\Omega\quad\Longleftrightarrow\quad
\Omega_w(L(w)g_0)=\Omega(f_0).$$

The arbitrary endpoint functionals need only be given at zero with the same Whittaker character as the chamber cells. Multiplicity one in each chamber gives `on_line`, expressing a functional as its window value times the normalized form. Apply this first to the pullback of the target functional along the translation. Then compare the pullback along $R$ to the source on $f_0$. In `Lift.exceptional_iff_windows` the source is the pullback along the conjugator. Thus the right hand value becomes $\Omega_\epsilon(L(\epsilon)f_0)$ and the functional equation has $\Omega_\epsilon\circ L(\epsilon)$ on its right hand side. No assumption about compact membership of the translating representatives is used in this central-fiber argument.

These consequences of multiplicity one and scalar specialization are derived for the two models in AGIKMS v3 (arXiv:2410.13504), §1.7, Theorem 1.8.1, §§2.1–2.3 and Appendix A.6. The normalized specialization, the coefficient relation and scalar cancellations are hypotheses of the limit result.
