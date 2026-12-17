# Whittaker heredity by compact averaging and the open orbit

`Langlands.Whittaker.bruhatHeredity` proves
[`BruhatHeredityStatement`](BruhatHeredityStatement.md). For the given
finite Bruhat decomposition and stabilizer conditions, the theorem gives
a complex linear equivalence
\[
 \operatorname{Hom}_{U_M}(\pi,\chi_M)
 \simeq
 \operatorname{Hom}_{U}\bigl(
   \operatorname{Ind}_P^G(\delta\cdot(\pi\circ q)),\chi\bigr).
\]
The groups \(G,M\) and the coefficient space \(V\) may lie in independent
universes. The proof uses smoothness of \(\pi\circ q\) on \(P\) and needs
no topology on \(M\) or \(V\).

Write \(\tau=\delta\otimes(\pi\circ q)\) for the representation of \(P\)
on \(V\). Restrict smooth induction to \(U\), then twist by \(\chi^{-1}\).
On the resulting space \(I\) the action is
\[
  (u\cdot f)(x)=\chi(u)^{-1} f(xu).
\]
The character has open kernel, so \(I\) is smooth. By
`Jacquet.Localization.relations_eq_twisted_ker`, its ordinary
coinvariants compute the \(\chi\)-localized quotient of the induction.
Indeed, multiplying \(u\cdot f-f\) by \(\chi(u)\) gives the relation
\(f(\,\cdot\,u)-\chi(u)f\).

## Removing the smaller cells

Suppose \(f\) is supported in \(O\cup PrU\), where \(O\) is an earlier
open union of cells. Fix a compact set \(C\) with \(PC=G\). The set
of \(x\in C\setminus O\) where \(f(x)\ne 0\) is compact, by local
constancy. It lies in \(PrU\). The openness of the map from \(P\times U\)
onto that cell gives a compact set \(D\subseteq U\) so that these points
can all be written \(pru\) with \(u\in D\). Indeed, take compact
neighborhoods of the right coordinates of lifts and use a finite
subcover of the images of the corresponding cylinders.

For a cell other than \(PwU\), the stabilizer hypothesis gives
\(p_0r=ru_0\) with \(\delta(p_0)=1\), \(q(p_0)=1\) and
\(\chi(u_0)\ne1\). Thus \(\tau(p_0)=1\).
The compact containment assumption, applied also to a compact open
neighborhood of the identity, supplies a compact open subgroup \(K\)
containing \(D\) and \(u_0\). The finite orbit mean \(f'\) of \(f\)
under \(K\) represents the same class in \(I_U\) and satisfies
\(f'(xk)=\chi(k) f'(x)\). At \(r\), covariance under \(p_0\) forces
\(f'(r)=0\), hence \(f'\) vanishes on \(PrK\).

If \(f'(x)\ne0\), some \(k\in K\) has \(f(xk)\ne0\). Write \(xk=ay\)
with \(a\in P\) and \(y\in C\). Then \(f(y)\ne0\). If \(x\notin O\)
then \(y\notin O\), so \(y\in PrD\) and \(x\in PrK\), a contradiction.
Thus the new representative is supported in \(O\). Induction on the
last index of the initial union reduces every class to the open cell
\(PwU\).

## Identifying the open cell

Put \(S=\{s\in U:wsw^{-1}\in P\}\), a closed subgroup of \(U\), and
\(\sigma(s)=\chi(s)^{-1}\tau(wsw^{-1})\). Define extension from compact
induction by
\[
 j(t)(pwu)=\tau(p)\bigl(\chi(u)t(u)\bigr),\qquad
 j(t)(x)=0\quad(x\notin PwU).
\]
The covariance of \(t\) under \(S\) gives independence of the coordinates.
On the cell, smoothness of \(\tau\), local constancy of the character
and \(t\), and openness of the orbit map give local constancy of \(j(t)\).
Lift the compact projected support of \(t\) to a compact set \(D\subseteq U\).
The image of \(wD\) in \(P\backslash G\) is closed, contains the projected
support of \(j(t)\), and lies over the open cell. Its complement gives
local constancy at every point outside the cell. The projected support
is itself closed by local constancy and covariance. The compact induction
construction for locally constant functions therefore gives the uniform
open stabilizer required in the smooth model.

Evaluation on \(wu\) proves injectivity. The factor \(\chi(u)\) in the
formula makes \(j\) equivariant for the twisted action on \(I\). Conversely,
if \(f\) is supported on the open cell, \(t(u)=\chi(u)^{-1} f(wu)\) has
the required covariance and is locally constant. Compactness of its
support modulo \(S\) follows by applying the compact coordinate argument
to \(C\cap\{f\ne0\}\) and using
\[
  Pwu=Pwv\quad\Longleftrightarrow\quad Su=Sv.
\]
This proves \(j(t)=f\).

## Coinvariants and duals

`coinvariants_map_injective_of_smooth` applies to \(j\), since every finite
set in \(U\) lies in a compact open subgroup. The reduction of support and
the restriction formula give surjectivity on coinvariants. For the open
cell, the compact open cover implies two-sided invariance of regular Haar
measures on \(U\) and \(S\). With a compatible quotient measure on
\(S\backslash U\), `compactCoinvariantIntegralBijective` identifies the
coinvariants of compact induction with \(V_S\) for \(\sigma\) by
\[
 [t]\longmapsto\int_{S\backslash U}[t(u)]\,d\nu(Su).
\]
The brackets in the integrand denote the class in \(V_S\), so the value
depends only on \(Su\). The integral is a finite sum for the locally
constant function of compact support on the quotient.

By the open stabilizer hypotheses, the endomorphisms \(\sigma(s)\)
coincide as a set with the endomorphisms
\(\chi_M(m)^{-1}\pi(m)\) for \(m\in U_M\). Hence the two spans of
coinvariant relations agree. Composing these linear equivalences and
passing to algebraic duals via `functionalsLocalizationDualEquiv`
reverses the direction of the coinvariant comparison and gives the
asserted equivalence. The theorem leaves its scalar normalization open.

## Relation to the sources

Rodier, *Modèles de Whittaker des représentations admissibles des groupes
réductifs p-adiques quasi-déployés*, author manuscript, V.2, Theorem 4
and Lemma 6 (PDF pp. 36–38), gives the heredity argument using double
cosets. Casselman–Shalika, *The unramified principal series of p-adic
groups II. The Whittaker function*, pp. 210–213, isolate the open cell
in Theorem 1.4 using Lemma 1.5 and identify its quotient in Theorem 1.6.
Here the stabilizer conditions supply the obstruction on the other cells,
and compact averaging removes them directly. The resulting functional
comparison is the dual form of Corollary 1.7 under the stated geometric
hypotheses.

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, v3, Appendix
D.2, pp. 181–182, invoke heredity to locate the generic constituent.
The present comparison concerns the entire induced representation.
Applying it to a packet also requires the group-specific geometry and
information on the constituents.
