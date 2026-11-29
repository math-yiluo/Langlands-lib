# Braid relations for the canonical type A Weyl lifts

For separated simple roots, each signed Weyl matrix fixes the two
positions of the other root and has column units one there. Exact
conjugation of the Weyl word therefore proves commutation of the
canonical lifts.

For adjacent simple roots, let \(a,b\) be their lifts in ascending
order, and let \(z\) be the Weyl lift on the first and third positions
with parameter \(+1\). The signed matrix of \(a\) sends the root of
\(b\) to this outer root and negates its parameter. The signed matrix
of \(b\) sends the outer root to the root of \(a\), again negating the
parameter. The exact conjugation law gives
\(aba^{-1}=z\) and \(bzb^{-1}=a\), hence \(aba=bab\).
`powerSimpleWeyl_satisfiesBraidRelations` makes the reduced-word
independence theorem applicable to these actual lifts.

Throughout, the extension is a supplied surjective homomorphism
\(q\colon W\to \mathrm{SL}_{r+1}(F)\) with central kernel, together with
a natural number \(e\) such that \(z^e=1\) for every \(z\) in the kernel
and such that the image of \(e\) in \(F\) is nonzero. Both conditions on
\(e\) are hypotheses of every declaration in this file.

`powerBruhatLiftData` combines the normalized monomial lifts with the
upper-unipotent splitting and its overlap law. The splitting is unique
under the two conditions on \(e\): the upper-unipotent group is then
uniquely \(e\)-divisible, and two splittings differ by a homomorphism to
the kernel, which is killed by \(e\). Without the condition
\((e : F)\neq 0\) uniqueness can fail. For \(F=\mathbb F_2(t)\) the
projection \(\mathrm{SL}_2(F)\times\mathbb F_2\to\mathrm{SL}_2(F)\) has
kernel killed by \(2\), and an additive map
\(F\to\mathbb F_2\) with value \(1\) at \(1\) changes the obvious
splitting of the upper root subgroup into a different one. This is the
hypothesis of Banks, Levy, and Sepanski,
*Block-compatible metaplectic cocycles*, §2, Lemma 1, printed p. 140
(PDF p. 10). The construction uses the Weyl words and the normalized
section of §1, printed pp. 134–138 (PDF pp. 4–8), and §2, Lemmas 1–3,
printed pp. 140–142 (PDF pp. 10–12).
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
