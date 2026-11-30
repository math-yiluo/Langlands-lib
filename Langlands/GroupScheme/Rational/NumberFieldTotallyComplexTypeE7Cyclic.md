# Cyclic cocycle vanishing in type \(E_7\) over totally complex number fields

`numberFieldTotallyComplexTypeE7Cyclic` proves
`NumberFieldTotallyComplexTypeE7CyclicStatement`. Every cocycle of a
quasi-split simply connected group of type \(E_7\) over a totally complex
number field is a coboundary on its given finite Galois cover of degree two
or three.

The proof constructs the pure twist using `finiteGaloisTwistExistence`.
In degree two, `quasiSplitTypeE7Splitting` gives a split maximal torus
after extension, and the identification of the two groups over the cover
transports it to the twist. Simple connectedness descends from that
identification. Comparison over the separable closure transports the Cartan
numbering. The quadratic splitting isotropy theorem gives a nontrivial split
subtorus, and a coordinate of this subtorus gives a closed copy of
\(\mathbb G_m\). In degree three,
`numberFieldTotallyComplexTypeE7CubicTwistIsotropy` gives such a copy directly.

`quasiSplitIsotropicTwistSplitLineReductionOnCover` gives a closed
cocharacter of the reference group over the ground field and a cochain on
the given cover. The adjusted cocycle lies in the centralizer of that
cocharacter on every test scheme. Its smooth closed representative lets the
proof lift the cocycle along the inclusion.
`numberFieldTotallyComplexTypeE7SplitLineCentralizerVanishing` trivializes
the lift on the same cover, so the original cocycle is a coboundary there.

The statement is the type \(E_7\) case over a totally imaginary number
field of Theorem 6.29 in Platonov and Rapinchuk, *Algebraic Groups and Number
Theory* (1994), §6.8, printed p. 378 (PDF p. 388). That theorem concerns
cyclic extensions of prime degree two or three, and a Galois extension of
degree two or three is cyclic. The book treats type \(E_7\) on printed p. 382
(PDF p. 392). Lemma 6.31, printed pp. 379–380, gives isotropy of the twist
in degree two. Lemma 6.32, printed pp. 380–381, together with isotropy in
lower rank gives it in degree three. Proposition 6.22, printed p. 378,
passes from isotropy to triviality of the cocycle through the centralizer
of a split torus. The Lean proof follows this division into two isotropy
branches and a centralizer argument.
[Chapter 6, Galois cohomology](https://www.sciencedirect.com/science/article/pii/S0079816908620711)
