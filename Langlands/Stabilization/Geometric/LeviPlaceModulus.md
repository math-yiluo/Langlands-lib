# Factorization of the radical modulus

`LeviPlaceModulusStatement` is a derived normalization identity for
induction in Arthur, *A stable trace formula I. General expansions*, §1,
pp. 16–22, (1.4), (1.6) and (1.7). It assumes `LeviRadicalScalesStatement`
and `UnipotentRadicalCellsStatement` throughout. The former compares Haar
scales on the product of the radicals. The latter, including its assertion
of almost-everywhere conjugacy under its representative hypothesis, is the
input to the parabolic decomposition used to define the character.

Fix a rational parabolic with prescribed Levi embedding on one component
over a number field $F$, a global central torus $Z$ and a finite set $V$
containing the archimedean places. Write $U$ for the unipotent radical.
`GlobalLeviEmbedding.RationalParabolic.placeRadical` maps $U(F_s)$ to
the local ambient component by the given inclusion followed by localization.
Denote this map by $j_s$.

For $y$ in the ambient Levi inside the height domain there is a unique
family of topological group automorphisms $a_s$ of $U(F_s)$ satisfying
all the following identities, with $s$ ranging over $V$.

$$
j_s(a_s(u))=y_s j_s(u)y_s^{-1},\qquad
\Delta(y)=\prod_s \Delta_s(a_s),\qquad
\sqrt{\Delta(y)}=\prod_s \sqrt{\Delta_s(a_s)}.
$$

Here $\Delta$ is the restriction to the Levi of the normalizer character
for the radical subgroup in the height domain. The local character is
`mulEquivHaarChar`, with convention $\Delta_s(a_s)\,(a_s)_*du_s=du_s$
for regular Haar measure $du_s$.
