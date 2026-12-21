# Coordinates on the dual of an orbit torus

This is a lattice calculation for the symmetric orbit appearing in
Kottwitz–Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer*, §3.4, pp. 7–8. It uses the
[geometric cocharacters](RootOrbitPoints.md) dual to evaluation of signed
integer functions at embeddings.

Write $e_i$ for the signed generator at $i$ and $y_i$ for the corresponding
cocharacter. For a choice of one positive embedding from each pair,
`exponent_axis` gives $\langle e_i,y_j\rangle=\delta_{ij}$ on positive
indices. Every character is the sum of its positive coordinates times
the corresponding $e_i$, since the other coordinates follow by negation.
Pairing this expansion against $y$ and using perfectness gives `expand_axis`,

$$y=\sum_{i>0}\langle e_i,y\rangle y_i.$$

Consequently values on the $y_i$ determine a dual point (`dual_ext`).
`OrbitTorus.dual` forms the character on cocharacters given by

$$y\longmapsto\prod_{i>0} b_i^{\langle e_i,y\rangle}.$$

`dual_axis` proves that its value at $y_j$ is $b_j$ for every embedding
when opposite entries are reciprocal. For positive $j$ a single factor
remains, and for negative $j$ the result follows by inversion.
