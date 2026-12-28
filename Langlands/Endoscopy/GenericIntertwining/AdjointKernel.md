# The Hermitian integrand on a common Levi

This is the pointwise step in the adjunction calculation for
nonarchimedean intertwining integrals. The motivation is regularity in
AGIKMS v3, §1.7, p. 25, and Arthur (2013), §2.3, pp. 82–83,
(2.3.8)–(2.3.10) and Proposition 2.3.1 under its induction hypotheses.
The parabolics can have a nontrivial common radical, as occurs in
reduction by stages in AGIKMS §§2.1–2.3.

`LeviParabolic.MeasuredSlice` gives representatives in the target
radical whose images carry the stated measure on the left quotient.
`MeasuredSlice.test` pulls back the weak integral using the pushforward
identity. The representatives need no injectivity hypothesis.

Let \(b\) be an invariant positive Hermitian form on a smooth Levi
representation. For sections \(f,g\) induced from twists by
\(\chi,\chi'\), `adjointKernel` is the scalar function
\(\Psi(x)=b(f(x),g(x))\), conjugate linear in the first variable.
The intersection of two open stabilizers fixes it on the right.
Unimodularity gives invariance on the left under the intersection of
the radicals. When \(\overline\chi\chi'=1\), the twists cancel on
the Levi, leaving the product of the conjugated source half modulus
and the target half modulus.

`forward` integrates this kernel over representatives in the target
radical. The second section is unchanged, so its value supplies a
smooth dual test for the first section. Conjugation gives the pairing
with the forward intertwiner in the first slot. `backward` uses the
first section as a smooth dual test and obtains the pairing with the
reverse intertwiner in the second slot. The proof uses the twisted
smooth functional of `OppositeIntertwiningHermitianAdjunction`. Both
formulas include absolute integrability and assume the respective
weak integrals are realized. Exchanging the two integrals after
compact averaging requires an additional measure comparison.
