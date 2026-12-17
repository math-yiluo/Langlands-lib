# Grading elements on the inducing Cartan

`VoganLieResolution.cartanVector H x y` represents $x+i y$ in the image of the complexified inclusion of a real Lie subalgebra. Tensor induction proves that these vectors exhaust the image.

Consider a real Cartan written as the sum of the split part of a parabolic pair and a compact Cartan of its zero Levi. `RealGrading.inducing_parts` writes a grading element as $e(a,t)+i e(b,s)$ for the given sum isomorphism $e$. Its adjoint is $e(a,-t)+i e(-b,s)$. If the element belongs to the derived algebra and the grading is real, `RealGrading.selfAdjoint` identifies the two expressions. Extracting the coefficients gives $t=b=0$, and `coefficient_mem_derived` puts $e(0,s)$ in the real derived algebra.

`imaginaryOnDerived_of_inducing` applies this calculation to the parameter sum in normalized parabolic induction. If the compact parameter vanishes on the indicated derived directions and the split parameter is imaginary, the sum is imaginary on derived real gradings. This is an internal reduction for unitary principal series.
