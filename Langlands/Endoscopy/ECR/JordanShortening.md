# Shortening repeated occurrences in the component quotient

This is the component group calculation in Proposition C.4.1 and Theorem C.4.3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, pp. 172–175. It works on good occurrences with their isomorphism and central relations. The labels have the form $(\rho,l)$ with $l>0$. For the distinguished label $b=(\rho,2x+1)$ we assume $2x$ is a positive integer. `JordanShortening P Q b` specifies how to recognize isomorphism from labels before and after shortening, how to read the dimensions, and how the surviving occurrences are embedded into the old index set. Only length-two copies of the distinguished block are removed. `shortenLabel` reduces the distinguished length by two and leaves every other label unchanged. Repetitions are allowed on both sides.

`respects` constructs the compatibility needed by `BlockProjection.Respects.quotient`. Equal labels either both disappear or give equal new generators. The map is surjective by coordinate projection. Each retained dimension changes by an even number, and every deleted dimension is even. The proof of `det` checks the two cases on basis vectors and then extends linearly.

For a character $\chi$ on the old full quotient, `Exceptional` records either of the two obstructions to descent.

* At length two some deleted generator has value $-1$.
* Above length two the values on a distinguished occurrence and an occurrence already carrying the shorter label disagree.

The proof of `descendable_iff` uses the fact that every generator value squares to one. The first test forces triviality on the deleted generators. For retained generators, the only new equalities of labels arise between the two lengths in the second test. Conversely each obstruction contradicts the corresponding generator condition. `descends_iff` uses `BlockProjection.Respects.factor_iff` and surjectivity to identify the absence of either obstruction with factorization of the character. These conclusions concern component groups alone. Identifying a divided derivative with the matching packet member also needs a weighted character identity.
