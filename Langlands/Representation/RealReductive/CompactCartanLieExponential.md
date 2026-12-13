# Exponentials of cyclic integral Lie actions

`lieActionExponential` is the exponential of a complex endomorphism of a finite-dimensional vector space. It uses the normed algebra in `AdjointEndNormed`, whose topology is the complex module topology. This extends the exponential convention for adjoint operators to operators on an arbitrary finite-dimensional module without choosing a topology on its vectors.

Evaluation of the exponential series on an eigenvector in basis coordinates gives multiplication by the exponential of the eigenvalue. For a complex Lie action $d$, `lieActionExponential_mul` proves

$$e^{dX}dY=d(e^{\mathrm{ad}(X)}Y)e^{dX}.$$

Indeed, the Lie homomorphism property makes the derivative of $e^{-z dX}d(e^{z\mathrm{ad}(X)}Y)e^{z dX}$ vanish. Specialization to the complexified Lie algebra of a real reductive group uses `complexAdjointUnits_exp`.

Suppose a Cartan weight vector generates the module and its weight is analytically integral. For a period in the Cartan subalgebra, the character evaluated at the identity shows that the exponential fixes the generator. The intertwining identity makes the fixed space Lie invariant, so cyclicity proves that the exponential is the identity on the whole module. This is `lieActionExponential_eq_one_of_period`, the period condition for integration to the compact group.
