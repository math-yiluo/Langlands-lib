# Reciprocity in a finite splitting field

Let $K/F$ be finite Galois with $K$ embedded in $\Omega=\overline F$.
Write $q$ for the restriction of a continuous projection $\rho$ to $K$.
For every $E$ between $F$ and $K$ write $j:E\hookrightarrow\Omega$ for the
composite embedding. `IsEmbeddedReciprocity` records two equalities.

1. The inverse image $A$ of $\operatorname{Gal}(K/E)$ under $q$ is
   `weilSubgroup ρ j.fieldRange`.
2. On this subgroup `SplittingCorrespondence.artin K ρ r A` is
   `TorusLLC.extensionReciprocity j r` followed by $E^\times\hookrightarrow K^\times$.

`SplittingReciprocityStatement` takes a nontrivially normed locally compact
field $F$ of characteristic zero, a finite Galois normed extension $K/F$,
a continuous $\rho$ with dense image, and `TorusLLC.NormalizedFamily ρ r`.
It states surjectivity of $q$, the two equalities above, the abelianization
property for every stabilizer and `IsSplittingInduced` for the transported
correspondence. It uses no assumption of normality of $E/F$.

The statement is derived from the restriction of a dense Weil image to
finite quotients (`Cover.finiteWeilMap_surjective`) and the comparison in
`TorusLLC.NormalizedFamily.induced_extension`. Indeed, $q(A)$ fixes exactly
$E$. Its embedded copy has the finite-dimensional module topology. The
inclusion cocharacter for the splitting by $K$ extends to the basis vector
for $j$ over $\Omega$, which is the coordinate used in that normalization.
The reciprocity map runs from the Weil subgroup to units and the formula
retains the same Frobenius convention as the given family.

The application uses the stabilizers in T. Kaletha, *On L-embeddings and
double covers of tori over local fields*, Amer. J. Math. 148 (2026), §2
p. 1235, the proof of Lemma 3.4.4 pp. 1244–1245, §4.1 p. 1252 and Corollary
5.3.3 p. 1264, source `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.
This intermediate statement addresses ordinary induced tori. The norm
identity between different stabilizers is a separate conclusion of
`StabilizerRelationsStatement`.
