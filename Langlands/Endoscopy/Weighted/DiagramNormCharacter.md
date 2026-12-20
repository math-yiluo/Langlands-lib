# Adapted root factors on a regular diagram

This construction supplies the root data used in the comparison with
Mœglin–Waldspurger I.2.2, pp. 32–33, and the unramified choices of I.6.3,
p. 164. The quadratic restriction at a symmetric root is the one in
Kottwitz–Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer*, §3.4, p. 7.

Let $K/F$ be a finite extension of a characteristic zero nonarchimedean
local field with its spectral norm. Given a root chart and group
regularity, `normCharacters` uses nontriviality of each sign involution
to construct the fixed-unit characters with exact norm kernels. For
odd residue characteristic `transferRoots` extends these characters
tamely, uses the trivial character at asymmetric representatives, and
uses `signedDenominator` in `NormCharacters.adapted`. In particular
the scaled Lie denominator is precisely the common signed denominator.

For a normal extension inside the separable closure the data satisfy
`RamifiedData`, and both denominators are units at unramified indices
when the period is prime to the residue characteristic. If $\epsilon$
also has prime-to-residue-characteristic order, `transferRoots_leading`
evaluates the leading root product times the type 3 correction using
`adaptedArgument` at the inertia-symmetric representatives. This follows
by substituting the unit property of the signed denominator into
`adapted_leading`. By `ramifiedProduct_fourth` the fourth power of this
corrected product equals one. The torus pairing is separate from this
root product.
