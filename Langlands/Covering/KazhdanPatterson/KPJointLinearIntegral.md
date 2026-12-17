# The ordinary ambient test as a finite adelic integral

Fix a number field, a positive integer $n$, and a finite set $V$ containing all nontame finite places. Use arbitrary Haar measures at the selected places and on the finite adelic group. `kpJointTailLaw` is Haar probability on a compact group, used here on the product of outside integral levels. `kpJointLinearMass` is the scale of `kpJointLinearCoordinates` for this probability, the product of the selected Haar measures and the finite adelic Haar measure. The open product scale theorem gives its strict positivity.

For selected Schwartz–Bruhat functions $f_v$, let $k$ be `finiteLinearTensor` applied to `kpJointFiniteLinear V f`. Assume $k$ is continuous and the local field comparisons are bicontinuous and fix the number field. Write $R_f(y)$ for the canonical right action after adjoining the identity infinite component to $y$, and $c$ for `kpJointLinearMass`. Then `kpAmbientTest.finite_apply` gives

$$
  \operatorname{kpAmbientTest}(\varphi,f)x
   = c\int k(y)\,R_f(y)\big(\operatorname{kpJointArchSquare}(\varphi)x\big)\,d\nu(y).
$$

The proof first computes the selected operator product after the outside fixed projection (`kpAmbientTestProduct.finite`). The open product integration theorem applies because `kpJointTensorPullback.linear` supplies the support and product identities, and `kpJointLinearMap_single` gives the prescribed local embeddings. Finally `kpAmbientArchSquare.tail` factors the original two-sided compression into that outside projection and the correlation compressed at the standard infinite compact. This derivation keeps the finite and infinite measure choices separate.
