# The scalar wave equation and the Casimir transform

The function `scalarWave` is the hyperbolic cosine of \(t\sqrt z\).
To prove uniqueness, subtract the candidate solution with the prescribed
initial displacement. If the difference \(d\) has zero initial
displacement and velocity, then \(d'-\sqrt z\,d\) solves a first-order
equation with zero initial value. Multiplication by its integrating
factor shows it vanishes. Applying the same argument to \(d\) proves
uniqueness, including the case \(z=0\).

The two exponential terms of `scalarWave` have equal integrals against
an even profile by changing \(t\) to \(-t\). This gives the stated
expression for `CasimirMultiplier.transform`.
