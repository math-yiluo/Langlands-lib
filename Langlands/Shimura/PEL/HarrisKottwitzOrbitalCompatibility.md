# Compatible product orbital quotient measures

Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §§4–5, uses compatible local orbital
measures in the adelic geometric sum. These constructions give the Weil
integration formula for the product quotient measures on the Harris group.

`splitFiniteCentralizerMeasure` transports the centralizer measures at the
selected prime and away from it through the finite group splitting.
`realFiniteCentralizerMeasure` transports the real and finite centralizer
measures to the group with the positive real split centre removed. The
ambient measure of the second splitting is `realFiniteAmbientMeasure`.

The compatibility proofs apply `twistedOrbitProductMeasure_isCompatible` with
identity twists and the closedness of the factor centralizers. Each lemma
assumes a second-countable finite adelic group, ambient and centralizer factor
measures finite on compact sets, and right-invariant, \(\sigma\)-finite factor
centralizer measures. With compatible quotient measures on each factor, the
Weil compatibility holds for `splitFiniteOrbitalMeasure` and
`realFiniteOrbitalMeasure` with their respective transported ambient and
centralizer measures.
