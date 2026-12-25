# Inverting χ-data and the product over root orbits

`inverseChiData` proves `InverseChiDataStatement`, the calculation for
\(\Delta_{II}\) in Arthur, *A stable trace formula III*, §6, Lemma 6.2,
p. 78. It uses the factor of Langlands and Shelstad, *On the definition
of transfer factors*, §§2.5 and 3.3 (pp. 16 and 24 of the separately
paginated text).

Pointwise inversion in the abelian group \(\mathbf C^\times\) preserves
multiplicativity, Galois covariance and the rule under negation of a root.
On a symmetric root the norm test gives either \(1\) or \(-1\), both
fixed by inversion. Continuity on the root field units follows by composition
with continuous inversion in \(\mathbf C^\times\).

Lean distributes the inverse over the finite product in `deltaII`.
For each representative it splits on whether the argument is zero.
At zero the extended character and its inverse both give zero. Elsewhere
the coercion from units to \(\mathbf C\) commutes with inversion.
For regular \(\gamma\), the chosen representative belongs to \(R\)
because it is a Galois translate of a root in \(R\setminus R_H\).
Consequently \(\alpha(\gamma)-1\) and \(a_\alpha\) are both nonzero,
and the factor is the image of a unit. The finite product is nonzero,
so multiplication by the inverse gives one. No global or inductive
stabilization result enters the argument.

## Hypotheses

The conditions `IsChiDatum` and `IsContinuousChiDatum` on \(\chi\) are
the inputs of the first two conclusions: each condition for
\(\chi^{-1}\) is derived from the same condition for \(\chi\). Of
`IsGaloisRootSet` only the stability of \(R\) under the Galois action
is used, in the regular case. The finite set \(R_H\), the function
\(a\) and the homomorphism \(\gamma\) are arbitrary. The regularity
condition \(\alpha(\gamma)\ne1\) for \(\alpha\in R\) is needed only
for the product of the two factors. The inverse equality holds without
it.
