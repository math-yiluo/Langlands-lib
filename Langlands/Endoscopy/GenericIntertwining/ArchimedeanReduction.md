# From ordered local coefficients to the smooth functional equations

This module combines the product of unnormalized integrals from AGIKMS v3 §1.7 with the reduction of §§2.1–2.3 and the scalar comparison for Theorem 1.8.1 (p. 27). It gives a conditional implication for smooth induction on `ParabolicPair`. All functionals are typed on the displayed induced representations.

## The initial region

`SmoothModel.Reduction` indexes the calculation by an ordered list of labels. A single label requires a realized integral and the corresponding one-step coefficient identity. A parabolic translation pulls back a functional and contributes the empty list. Multiplication uses the chart, pushforward measure equality, and absolute convergence of `Product.eq_align_comp`. The right factor takes the final Whittaker functional pulled back along `Product.align`. This is where the right Levi discrepancy acts, exactly once. In `Reduction.coefficient` induction first applies the right coefficient identity to the image under the left operator, then the left identity to the original section. The product of coefficients in the concatenated list thus sends the final Whittaker value to the initial one.

## Specialization

`WeylLift.Ordered` uses the signed inversion roots as labels and a Shahidi product for each label. The list must enumerate the inversion set without repetition. Stability, the decomposition of the Arthur line, and the ordered integral reduction are inputs. `Ordered.comparison` substitutes `Assembly.coefficients_eq` and uses `Assembly.reduction` to compare with the inverse of the full Arthur scalar off zero. `Comparison.ofArthur` supplies the limit of the combined scalar. Meromorphicity of the paired unnormalized operator on flat sections and continuity of its normalized counterpart at zero are required separately.

With flat lifts and Jacquet continuation, `Ordered.whittaker` concludes $\Omega_w\circ N=\Omega$ at zero. In `Ordered.exceptional` the source is the pullback of $\Omega_\epsilon$ by the compact parabolic translation. The result is $\Omega_w\circ N=\Omega_\epsilon\circ L(\epsilon)$, as needed in the determinant-minus-one case. The proof uses flatness of the translated family. The existence of the geometric decompositions, the individual coefficient laws, the analytic inputs, and the passage from a connected model to full orthogonal data are outside this implication.
