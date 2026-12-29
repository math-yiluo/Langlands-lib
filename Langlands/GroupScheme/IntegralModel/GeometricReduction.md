# Comparing reductions of inertia-fixed sections

`IntegralModel.GeometricReductionStatement` is an internal comparison problem
for smooth affine groups over a nonarchimedean local field. It arises in
passing from an integral model at the origin of a split chart over a
separable closure to a model over the original valuation ring.

Let \(F\) have residue field \(\kappa\) of cardinality \(q\) and
characteristic \(p\). Let \(M\) be an integral model of \(G_{F^{\rm sep}}\)
over the integers of \(F^{\rm sep}\). For a subgroup \(A\) of its integral
sections and \(a\in G(F^{\rm sep})\), write \(f(x)=a^{-1}x_\eta a\), where
\(x_\eta\) denotes the generic point of the section in coefficient coordinates.
Assume that inertia fixes every \(f(x)\) and the absolute Galois group
preserves \(f(A)\). Fix an absolute automorphism \(\sigma\) acting on the
residue field of the separable closure by the \(q\)-power map.

The statement asks for a smooth integral model \(N\) of \(G\) over
\(\mathcal O_F\) and a homomorphism
\(\rho:A\to N_\kappa(\overline{\kappa})\). It asks that
\(f(y)=\sigma f(x)\) imply \(\rho(y)=\varphi\rho(x)\), where \(\varphi\)
is an automorphism of \(\overline{\kappa}\) over \(\kappa\) acting by
\(q\)-th powers. Writing \(r\) for reduction in \(M\), the remaining
requirements say that every element of \(\rho(\ker r)\) and of
\(r(\ker\rho)\) is killed by some power of \(p\). The exponent may depend
on the element.

These conditions let a torus in the image of \(r\) appear as a quotient
of a subgroup of the image of \(\rho\). The reason is that the geometric
points of a torus in characteristic \(p\) have trivial \(p\)-primary torsion.
The module states the comparison and leaves its existence assertion open.
