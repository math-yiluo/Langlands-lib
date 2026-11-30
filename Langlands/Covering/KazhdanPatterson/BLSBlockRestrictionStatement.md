# Restriction of the normalized cocycle to an inserted block

`BLSBlockRestrictionStatement` states the cocycle restriction to the
copy of \(\mathrm{GL}_r(F)\) on a consecutive coordinate interval of
\(\mathrm{GL}_s(F)\). Entries outside the interval are the corresponding
identity entries. The normalized Bruhat cocycle in the larger rank
restricts to the independently constructed normalized Bruhat cocycle
in the smaller rank. Both use the same determinant twist \(c\).

Both cocycles are `steinbergKPCocycle`: the factor cocycle of the Bruhat
section of Banks, Levy and Sepanski in the pushout of the type A
Steinberg extension, pulled back along the bottom-right determinant
embedding with their determinant correction, and twisted by the
\(c\)-th power of the symbol \(H\) on the determinants. The equality is
pointwise for this block-compatible representative. It is a different
cocycle from the representative printed in Kazhdan and Patterson, §0.1,
p. 39 (PDF p. 6). Under the hypotheses below, at \(c=0\) and with \(H\)
the Hilbert symbol, the torus formula of the block-compatible cocycle
is the one printed there. For general \(c\) the two torus formulas agree
after the same determinant twist \(H(\det g,\det h)^c\), that of printed
p. 41 (PDF p. 8), is applied to both. Banks, Levy and Sepanski note on
printed p. 132 (PDF p. 2) that the printed untwisted representative
agrees with theirs on the torus and does not satisfy their block
formula. The statement does not concern that representative.

The statement uses the finite-exponent Steinberg pushouts. The
coefficient group is killed by \(n\), which is nonzero in the field.
The two kernels are central and their coefficients on torus defects
are the inverse values of the same skew bilinear symbol. The
smaller torus-defect quotient projects injectively to the special
linear group. These are the hypotheses used to specify the actual
pushouts and compare them along the inclusion. The determinant twist
is the same on the two sides because block insertion preserves the
determinant.

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
§3, Corollary 9, printed pp. 154–155 (PDF pp. 24–25), give the restriction
for the untwisted block-compatible cocycle. The additional determinant
twist is from Kazhdan and Patterson, *Metaplectic forms*, §0.1,
printed pp. 41–43 (PDF pp. 8–10). This file states the proposition and
does not prove it.
[Banks–Levy–Sepanski](https://doi.org/10.1515/crll.1999.507.131),
[Kazhdan–Patterson](https://doi.org/10.1007/BF02698770)
