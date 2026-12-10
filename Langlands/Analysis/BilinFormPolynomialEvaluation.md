# Evaluation of the polynomial Laplacian

`evalPolynomialDerivativeCLM` is the continuous linear functional obtained by pairing the evaluated coordinate partial derivatives of a multivariate polynomial with a direction. Induction on the polynomial, using the product rule for multiplication by a coordinate variable, identifies this functional with the Fréchet derivative.

A complex polynomial evaluated along a real continuous linear map is smooth. Restriction of scalars and the chain rule identify a real directional derivative of this evaluation with the evaluation of the corresponding complex polynomial derivative. Applying the same identity twice computes the real second derivatives.

`bilinFormLaplacian_evalPolynomial_comp` compares the real analytic and complex polynomial Laplacians when the real basis maps to the complex basis and the complex form restricts to the real form. The form compatibility identifies the two dual bases, so the second derivative identity can be summed in those bases.
