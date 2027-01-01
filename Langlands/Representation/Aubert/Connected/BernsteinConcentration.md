# Concentration by cuspidal support size

`Langlands.Aubert.General.RationalPointFamily.RationalBernsteinConcentrationStatement`
uses a maximal split torus $T$ and a generic cocharacter of a connected
reductive group over a nonarchimedean local field. For every $t$ let $P_t$
be `rationalFiniteRank` at $t$. This requires finite length and cuspidal
rank $t$ for all irreducible subquotients. For $X$ satisfying $P_t$, put
$d=\operatorname{rank}(T)-t$, with natural number subtraction. Then

* `rationalRegularExt` of $X$ in every degree $n\ne d$ is a zero object.
* Its value in degree $d$ satisfies $P_t$.

This file states these assertions. `BernsteinDegree` relates the degree for
an actual support Levi to its rational character rank, including the split
centre. The use of $P_t$ groups together components with the same number
of retained roots. It allows the inertial class to change under duality and
does not specify the new class.

The concentration and finite-length assertions originate in Bernstein,
*Representations of p-adic Groups*, notes by Rumelhart, §5.1, Theorem 31,
p. 100 (`bernstein-rumelhart-1992-representations`). The support-size
formulation follows Cheng and Kaletha (`cheng-kaletha-2607-10660-v1`),
Definition 2.4.1, p. 10 and Theorem 2.5.1, p. 12. The functor takes Ext
in the full smooth category as in `BernsteinFiniteness`.
