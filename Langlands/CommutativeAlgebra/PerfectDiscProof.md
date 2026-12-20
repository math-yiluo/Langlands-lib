# Proof of coordinates on a complete disc with perfect residue field

`Langlands.CommutativeAlgebra.perfectDisc` proves
`Langlands.CommutativeAlgebra.PerfectDiscStatement`.

Existence comes from
`Stacks.EppTheorem.exists_powerSeriesRingEquiv_of_irreducible`, which gives
a ring isomorphism \(e:K[[X]]\to R\) with \(e(X)=\pi\) inducing the
identity on residues. Its equal characteristic hypothesis
\((\operatorname{char} K)\cdot 1_R=0\) holds because the prime characteristic
\(p\) of \(R\) passes to the residue field \(K\).

The private lemma `disc_ext` is the uniqueness principle. Let \(R\) be a
local ring of characteristic \(p\) that is Hausdorff for its maximal ideal
\(\mathfrak m\), let \(k\) be perfect, and let \(f,g:k[[X]]\to R\) agree on
\(X\), send \(X\) into \(\mathfrak m\), and agree modulo \(\mathfrak m\) on
constants. Given \(a\in k\) and \(n\geq 0\), take \(b\) with \(b^{p^n}=a\).
Then
\[
f(a)-g(a)=\bigl(f(b)-g(b)\bigr)^{p^n}\in\mathfrak m^{p^n}\subseteq
\mathfrak m^n .
\]
Separatedness gives \(f(a)=g(a)\) for every constant, so
`powerSeries_hom_ext` gives \(f=g\). No continuity hypothesis is used.

Applying `disc_ext` to \(f\) and to \(e\circ\iota_*\), where \(\iota_*\)
applies \(\iota\) coefficientwise, proves the relative formula. Applying it
to the ring maps underlying two isomorphisms with the stated properties
proves uniqueness.
