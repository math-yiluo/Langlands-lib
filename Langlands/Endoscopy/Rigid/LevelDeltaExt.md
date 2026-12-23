# Detecting maps on the identity coordinate

These auxiliary lemmas concern the finite levels and transition maps of `Gerbe` and the identity-coordinate map `levelDelta` of `TateNakayama`. They let one use equivariance on the inverse limit to compare finite-level maps.

`levelCharacter_delta` computes the product character with exponent one on $\delta_e(x)$ by its single possible nonidentity entry. For `levelDelta_lift`, let $n$ be the order of the given level and take compatible rational powers $d:\mathbb Q\to K^\times$ with $d(1)=x$. At each level of order $m$ put $d(n/m)$ at the identity and one elsewhere. This is $m$-torsion because $x^n=1$. Taking the product over a quotient fibre and raising to the ratio of the orders sends this element to the prescribed element at the lower level. Thus $\delta_e(x)$ lifts to the inverse limit.

For `levelDelta_ext`, write a representative of any point as a product of maps each supported at a single coordinate. Each factor is a Galois translate of an identity-coordinate point, by applying the inverse automorphism to its value. Lift that point to the inverse limit and use equivariance there. Equality on all $\delta_e(x)$ therefore implies equality on all the factors, and hence on the quotient.
