# Ordinary torus families and the signed induction formula

Let $K/F$ be finite Galois with group $G$, and let $q:W\to G$ be a
continuous surjection from a topological group. Write $W_H=q^{-1}(H)$
for $H\leq G$ and $r_H(v)=\operatorname{art}(W_H,v)$, valued in $K^\times$.
Only values with $v\in W_H$ enter the formulas.

## Common data

`SplittingCorrespondence q` assigns to every $F$-torus split by $K$ a
homomorphism $L_T$ from continuous cocycles in the analytic dual in
$K$-cocharacter coordinates to continuous characters of $T(F)$.
`IsSplittingCorrespondence` requires `IsOrdinaryTorusLLC` for each such
torus and `IsNaturalTorusLLC` for every morphism between them. These are
the conditions of `TorusLLC.IsNaturalCorrespondence` restricted to a common
splitting field, with the Galois action on that field.

`IsStabilizerNorm` says that if $H\le J$ and $v\in W_H$, then
$$ r_J(v)=\prod_{sH\in J/H}s(r_H(v)). $$
The equality is required for every choice of left coset representatives.
For $r_H(v)\in (K^H)^\times$ this is the norm to $K^J$, since restriction
identifies these cosets with the embeddings over $K^J$. `IsStabilizerSurjective`
says every unit fixed by $H$ occurs as $r_H(v)$ for some $v\in W_H$.

`IsSignedOrdinaryFamily` combines the splitting correspondence with
surjectivity of $q$, the norm identity, `CoverDatum.IsArtinFamily` for all
signed data, and `CoverDatum.IsInductionCompatible` for all such data on
tori split by $K$. In particular the map $r_H$ depends only on the Weil
subgroup, even across different tori. The Artin condition includes the
nonnorm condition for the square of an element exchanging two indices.

## From one cocharacter to an orbit

`IsOrbitNormalized` is a test derived from the induced-torus normalization.
For $v\in W_H$ and $\nu\in X_*(T_K)^H$ there must be a point $t\in T(F)$
with the following two properties for every character $\chi$ of $T_K$,
every choice of representatives and every ordinary cocycle $z$.

$$
 \chi(t)=\prod_{sH\in G/H}s(r_H(v))^{\langle\chi,s\nu\rangle},
 \qquad (L_T z)(t)=z(v)(\nu).
$$

Indeed the map $\operatorname{Res}_{K^H/F}\mathbb G_m\to T$ associated to
$\nu$ sends the basis cocharacter indexed by $sH$ to $s\nu$. Its value on
$r_H(v)$ gives the first formula. Naturality and evaluation at the identity
embedding give the second. This formulation avoids choosing a model for the
absolute closure in the test itself.

`SignedInductionStatement` states that ordinary naturality with the ordinary
LLC laws, this test and the two surjectivities imply the full induction
formula of `GenuineCorrespondence`. It allows any characteristic and any
topologies on the fields. In the symmetric case the orbit torus has signed
permutation lattices. The distinguished coordinate of the point in the test
then receives exponents $1$ and $-1$ at the two embeddings over the pair,
giving $x/\tau(x)$. For an asymmetric index it receives just $x$. The
conclusion uses any right transversal in $W$ for the pair stabilizer, and
its hypothesis on the one-dimensional parameter is exactly `IsPairParameter`.
This file states the implication. It makes no local existence assertion.

## Source and scope

T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. 148 (2026), source `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`,
§2 p. 1235, Lemma 3.4.4 and its proof pp. 1244–1245, §4.1 p. 1252,
Corollaries 5.3.3–4 pp. 1264–1265, Proposition 5.4.6 pp. 1267–1268 and
(5.5.1) p. 1274. The stabilizers are of indices as in §2. The induction
formula isolates the ordinary calculation in the proof of the lemma.
The norm condition generalizes the inclusion calculation of Corollary
5.3.3 to all nested subgroups. Both formulas use reciprocity from the
Weil group to units with the same convention as $L$. There is no choice
of Frobenius sign in the abstract implication.
