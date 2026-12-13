# Partial orbital integration through a product

Given a topological group isomorphism $D:H\times J\to G$ and an element of $G$, `orbitalSlice` integrates the function $x\mapsto f(D(x,y))$ over the twisted orbit quotient in $H$. This defines a function of $y\in J$.

Suppose the twist corresponds under $D$ to the product of the two twists. `twistedOrbitalIntegral_eq_slice` expresses the full orbital integral for `twistedOrbitProductMeasure` as the orbital integral of the slice in $J$. The proof pulls the integral back along `twistedOrbitProductHomeomorph`, uses Fubini with the first factor integrated first and computes the resulting integrand on quotient representatives. It requires integrability of the full orbit function and the indicated countability and measure hypotheses.

If the original test in product coordinates is $\sum_i c_i a_i(x)b_i(y)$ and each first-factor orbit function is integrable, `orbitalSlice_sum` computes the slice as $\sum_i c_i O(a_i)b_i(y)$ with $O$ the first orbital integral. It applies linearity to the finite sum at each fixed $y$. Thus the second-factor summands require no separate integrability hypothesis.
