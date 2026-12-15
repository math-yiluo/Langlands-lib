# Strict decrease on a proper submodule

`langlandsSubquotientBound` proves `LanglandsSubquotientBoundStatement`. The proof uses the leading term and growth comparison of Borel–Wallach, *Continuous Cohomology*, second edition, IV.4.4–4.9 and IV.4.13. To get strictness even for repeated constituents, it tracks the location of the first vector of a matrix coefficient.

## Vanishing

In an admissible representation unitary on the maximal compact subgroup, a proper stable submodule has proper invariant Hilbert closure, since taking Harish-Chandra vectors recovers the submodule. Its orthogonal complement is compact-subgroup invariant and contains a nonzero Harish-Chandra vector. In an induced module we can translate this vector by a compact element so that its test value in the leading coefficient formula is nonzero. This is `orthogonal_test`.

For any first vector in the submodule, the matrix coefficient against this test vector vanishes identically. Taking the normalized limit along an open ray and varying the zero Levi element shows that the image of the first vector in the leading coefficient formula is zero, by irreducibility of the inducing representation. Hence the normalized limit is zero against **every** second vector (`zero_limit`).

## A coefficient from the quotient

Apply `orthogonal_test` instead to the kernel of the Langlands quotient map for the first induction. The resulting second vector annihilates this kernel. Choose a first vector with nonzero leading image and a zero Levi translate giving a nonzero pairing. Realize the designated submodule of the other induction on its Hilbert closure and compose its map to the common quotient with the identification on Harish-Chandra vectors. The quotient coefficient transfer theorem gives the same coefficient in this realization. Including back into the second induction retains the first vector in the designated submodule (`shared_limit`).

## Comparison

Write $a,a'$ for the trace duals of the real parameters and $B$ for the trace form. On the ray through $a$, compare the nonzero normalized limit with the closed chamber bound for the second induction. Subtracting the common minimal-parabolic rho correction and letting the error tend to zero gives $B(a,a)\le B(a',a)$. If $B(a',a')\le B(a,a)$, positivity on the minimal split part applied to $a-a'$ forces $a=a'$.

The open chamber then determines the same zero Levi subgroup. Along this common ray the rho corrections agree and the exponents have equal real parts. The normalized limit for the second induction vanishes by `zero_limit`. The exponential normalization lemma applied to both limits identifies the exponents, contradicting uniqueness of the limit. This proves the strict inequality.
