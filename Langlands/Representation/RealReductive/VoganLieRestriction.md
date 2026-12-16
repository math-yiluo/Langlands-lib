# Central character restrictions from covariance

This internal argument extracts extra constraints on a Harish-Chandra
parameter from nonzero cohomology. It combines `VoganLieCentral` and
`VoganLieEvaluation`.

An element $u$ of the enveloping algebra agrees with a central element $z$
in the sense of `ActsAsCentral` if $f(uy)=f(zy)$ for every right factor $y$
and every scalar covariant $f$. This is closed under addition and
multiplication. For products, replace the first factor by its central
representative, commute it past the second factor and replace that factor
as well. Every generator in the covariance algebra agrees with the scalar
specified by the covariance functional.

Suppose the center acts on the representation by a character $\psi$ and the
complex of covariants has nonzero cohomology. If zero agrees with $z$, then
$\psi(z)=0$, since otherwise rescaling $z$ would give a central operator
acting by the identity and forcing acyclicity.

Let a commutative algebra map into the enveloping algebra and have a family
of characters indexed by Cartan parameters which separates its elements.
`centralEvaluation` assigns $\psi(z)$ to a polynomial when the polynomial
records the values of an element of this algebra whose image agrees with $z$.
Separation and the preceding vanishing prove that the only possible value
for the zero polynomial is zero, giving a partial evaluation.

`parameter_of_centralEvaluation` assumes in addition that each ambient
central element has such a representative giving its shifted Verma values.
The extension lemma then gives a parameter $\Lambda$ simultaneously
satisfying $(\Lambda+\rho)(X)=\chi(X)$ for every Cartan element in the
covariance algebra whose generator has a representative with these shifted
linear values. Here $\chi$ is the covariance functional.
