# The induced formula in finite splitting coordinates

Let $K/F$ be finite Galois and $E$ any intermediate field. The definitions
in `SplittingCorrespondence` use the torus $P=\operatorname{Res}_{E/F}\mathbb G_m$.
`inducedUnits` identifies $P(F)$ with $E^\times$ using the right unit
isomorphism $E\otimes_F F\simeq E$. `splits` applies normality of $K/F$
to elements of $E$, whose minimal polynomials are unchanged on inclusion in
$K$. Thus `induced_split` can use the splitting of $P$ by embeddings, and
`inclusionCocharacter` is the coordinate vector for $E\hookrightarrow K$.

Write $H=\operatorname{Gal}(K/E)$, $W_H=q^{-1}(H)$ and
$r_H(v)=\operatorname{art}(W_H,v)$. `IsSplittingInduced` requires for
$v\in W_H$ a unit $x\in E^\times$ with image $r_H(v)$ in $K^\times$ and
$$
 (L_P z)(x)=z(v)(e_{E\hookrightarrow K})
$$
for every cocycle $z$ on $P$. This is the finite splitting version of
`TorusLLC.IsInducedNormalized`. The field $E$ need not be normal over $F$.

`OrbitEvaluationStatement` states that this condition and
`IsSplittingCorrespondence` imply `IsOrbitNormalized`. The formula comes
from the morphism $P\to T$ defined by an $H$-fixed cocharacter $\nu$ of
$T_K$. On lattices it sends $e_{s|_E}$ to $s\nu$. Pairing with a character
of $T_K$ gives the exponents in the orbit product. Evaluation of the pulled
back parameter at the inclusion gives evaluation at $\nu$. This is a
field-independent implication for the indicated continuous map $q$ and
topology of $F$. It does not assert existence of the ordinary correspondence.

The calculation is a general form of the ordinary induced-torus step in
T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. 148 (2026), §2 p. 1235 and the proof of Lemma 3.4.4
pp. 1244–1245, source `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.
The test here uses arbitrary fixed cocharacters. The sign of reciprocity
is the one used by the induced formula throughout.
