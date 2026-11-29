# Surjectivity of the arithmetic Hilbert symbol at a uniformizer

`Langlands.KTheory.HilbertNormResidueSurjectivityStatement` takes a
nonarchimedean local field \(F\), a positive natural number \(n\) (`NeZero n`),
and a witness `hζ : (primitiveRoots n F).Nonempty`. For every field unit
`π : Fˣ` with `normalizedUnitOrder F (.ofMul π) = 1`, the map
`fun a : Fˣ => hilbertNormResidue hζ a π` is onto `rootsOfUnity n F`.
The local-field hypothesis covers both equal and mixed characteristic.

## Derivation

The order-one condition makes \(X^n-\pi\) Eisenstein over the valuation
ring of \(F\), so adjoining a root \(\beta\) gives an extension of degree
\(n\). All \(n\) distinct roots \(\zeta^i\beta\) lie in \(F(\beta)\) for a
primitive \(n\)-th root \(\zeta\) in \(F\). Thus \(F(\beta)\) is the
radical splitting field \(R\), and \(R/F\) is abelian Galois. Its Kummer
character \(\sigma\mapsto\sigma(\beta)/\beta\) is injective because \(\beta\)
generates \(R\). The Galois group and \(\mu_n(F)\) both have order \(n\),
so the character is onto. The fixed-uniformizer Hilbert symbol is the
composite of the surjective `arithmeticFiniteArtin F R` with that
character.

## Sources

C. C. Moore, *Group extensions of p-adic and adelic linear groups* (1968),
§3, printed p. 170 (p. 14 of the retained PDF), uses generation of the
roots of unity by the norm-residue values to identify \(S_0(A)\) with
\(\operatorname{Hom}(E_F,A)\). The fixed-uniformizer assertion strengthens
this range-generation input. The source ID is `moore-1968-group-extensions`
and the retained SHA-256 is
`dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`.
[Moore, §3, p. 170](https://www.numdam.org/item/PMIHES_1968__35__5_0.pdf#page=15)

J. Milnor, *Introduction to Algebraic K-Theory* (1971), §15, Remark
15.10, printed p. 152 (PDF p. 154), gives the finite reciprocity
isomorphism and the quotient formula on a radical of the second entry.
Remark 15.9, printed p. 151 (PDF p. 153), gives the arithmetic Frobenius
convention. The source ID is `milnor-1971-introduction-algebraic-k-theory`
and the retained SHA-256 is
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
[Milnor, Introduction to Algebraic K-Theory](https://www.jstor.org/stable/j.ctt1b9x0xv)
