# Specialization of opposite intertwining families on a complex line

`Langlands.Endoscopy.UnitaryGerm.SpecializationStatement` isolates a conditional analytic step in the maximal reflection argument. Let $V,W$ be complex vector spaces equipped with positive definite Hermitian inner products $A,B$, given by `InnerProductSpace.Core`. No topology on the two spaces is part of the hypotheses. Let $R(z):V\to W$ and $S(z):W\to V$ be linear for each complex $z$.

Assume `MeromorphicFamily` for each family. For every fixed input the output lies, on some punctured neighborhood of zero, in a fixed finite-dimensional subspace. Every coefficient formed with an algebraic linear functional is meromorphic at zero. The subspace and neighborhood can depend on the input.

Assume also `AxisLaws`. On $z=it$ for real $t\ne 0$ sufficiently close to zero, require

$$
 S(z)R(z)x=x,\qquad R(z)S(z)y=y,\qquad
 B(R(z)x,y)=A(x,S(z)y).
$$

The neighborhood may depend on the vectors in each identity. The filter `axis` is the image of the punctured real neighborhood filter under $t\mapsto it$.

Then there exists a complex linear equivalence $e:V\simeq W$ such that `Value R e.toLinearMap` and `Value S e.symm.toLinearMap`. In detail, each coefficient $\ell(R(z)x)$ agrees off zero near zero with an analytic germ having value $\ell(e x)$ at zero, in the sense of `LocalFactor.ExtendsAtZero`. The same holds for $S$ and $e^{-1}$. This conclusion is independent of the initially assigned $R(0),S(0)$.

## Conventions for specified values

`Continued` requires meromorphic coefficients and agreement of each assigned value with the punctured limit when it exists. A coefficient with a pole is allowed. `LocallyFinite` asks for finite-dimensional containment for each fixed input on a neighborhood **including** zero. `Regular` means that all the coefficients themselves are analytic at zero, including their assigned values.

## Mathematical origin and scope

Arthur, *The Endoscopic Classification of Representations*, Proposition 2.3.1, p. 83, (2.3.9)–(2.3.10), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Proposition 3.3.1, p. 54, (3.3.7)–(3.3.8), supply the model for the two laws. These propositions use classification hypotheses in smaller degrees. For normalized operators between parabolics with a common Levi, multiplicativity with equal initial and final parabolics gives both products, using the identity for equal parabolics. The adjoint parameter $-\overline z$ equals $z$ on the imaginary axis. Only the punctured identities enter the statement here.

The one-variable formulation is a derived analytic lemma. Positivity and finite-dimensional containment let one test for poles by examining norms along the axis. Finite expansions also permit passage to the limit in products. The motivation is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, Theorem 6.5.1, Step 4, pp. 116–117. Applying the lemma there requires identifying the two families in fixed spaces, establishing the hypotheses for the relevant packet and normalization, and transporting the specialization to the Weyl-translated induction. This statement makes no assertion of those representation-theoretic inputs.
