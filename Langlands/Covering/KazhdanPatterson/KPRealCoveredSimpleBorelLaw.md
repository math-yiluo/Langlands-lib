# The real Borel law for a covered simple intertwining integral

`kpCoveredLocalIntertwiningIntegral_simpleReflection` reduces the integral
over the inversion coordinates of an adjacent transposition to one additive
variable. The equivalence of measures is evaluation at the unique inversion
coordinate.

`KPRealCoveredSimpleBorelLawStatement` describes the two local Borel
transformations for this integral over the real field. A function invariant
under the canonical upper splitting gives an integral invariant under the
same splitting. A diagonal lift acts on the integral by the inducing scalar
for its conjugate by the inverse Weyl lift, times the absolute Jacobian of
the root coordinate. The proof uses `kpRealSimpleBorelCovariance` with
identity diagonal or identity unipotent, respectively.

These are the rank-one inversion-coordinate transformations used for the
intertwining operators in Kazhdan–Patterson, *Metaplectic forms* (1984),
§I.2, Proposition I.2.3.
