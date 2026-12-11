# Finite descent of algebraic field-valued points

Let \(X\) be locally of finite type over a field \(K\), and let
\(\operatorname{Spec}\Omega\to X\) be a \(K\)-point with \(\Omega/K\)
algebraic. `exists_finite_field_point_descent` factors this point over \(K\)
through \(\operatorname{Spec}L\) for a finite extension \(L/K\) embedded in
\(\Omega\).

Take \(L=\kappa(x)\), where \(x\) is the image of the unique point of
\(\operatorname{Spec}\Omega\). The morphism to \(X\) factors through this
residue field. The stalk map from \(K\) is essentially of finite type, and
this property passes to the residue quotient. The induced embedding into
\(\Omega\) makes \(L/K\) algebraic. An algebraic extension essentially of
finite type is finite.

`HasFiniteFieldPointDescent` records the finite extension, the point
factorization, and its compatibility with the structural morphism
over a smaller field \(k\). `exists_finite_field_point_descent_over`
proves this property by applying the residue field construction to
the base change to \(K\) and projecting the descended point back to \(X\).
