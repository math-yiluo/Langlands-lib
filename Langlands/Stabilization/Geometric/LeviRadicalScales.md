# Normalizing local Haar measures on the unipotent radical

`LeviRadicalScalesStatement` concerns the measure in the constant term
integral used for Levi restriction and unipotent induction in Arthur,
*A stable trace formula I. General expansions*, §1, (1.7), and §2,
pp. 30–34. The assertion is a consequence of Haar uniqueness and the
product realization of the radical in `LeviLocalRadical`.

Fix a rational parabolic on a component and a finite set $V$ containing
all infinite places. Let $U_v$ be the points of the unipotent radical over
the completion at $v$. Write $P(du)$ for `radicalHaar`, the pushforward
of the product of Haar measures $du_v$ on $U_v$ to the radical in the
height subgroup. For Haar measures $m,n$ on the same group write
$[m:n]$ for the positive scalar with $m=[m:n]n$. Then
$$
 [P(du):P(eu)]=\prod_{v\in V}[du_v:eu_v].
$$

Now fix integration data `D` for a Levi induction. Suppose local Iwasawa
choices for its rational parabolics give exactly its compact subgroups
on the target height domains. Choose $q\in V$ and an initial family of
Haar measures on the local radicals for all source components. There
is a unique family of local Haar measures agreeing with this family away
from $q$ whose `PlaceIntegral` gives `D` under `integration`. Thus
choosing $q$ infinite allows every finite-place measure to be retained.
The prescribed radical measure in `D` determines the normalization on
each component. This statement does not select the measure required for
a given constant term relation or assert that `D` realizes that relation.
