# Levels on rational twisted Levi spaces

`FixedCenterTrivial` is the condition on the restriction of $\omega$ in
Lemaire–Mœglin–Waldspurger §§2.1 and 2.9. It tests the rational points
whose scheme inner automorphism is the identity and which the twist
fixes. `UnramifiedSource` collects quasi-splitness, a splitting over
the inertia fixed field, the reductive integral model identifying the
source level, and this fixed-center condition. The source already
has finite geometric outer order. Its level is preserved by the twist
and the character is trivial on the level. The compatibility of
endoscopic pinnings and levels is separate from these source conditions.

A `RelevantLevi U W` consists of a rational parabolic $P$ with rational
Levi $M$, and an element $x$ of the ambient level $K$ such that
$\operatorname{Int}(x)\alpha$ preserves the pair and induces $\beta$ on
$M$. Write $i$ for the inclusion of $M$ into $G$. Then the twisted
Levi chart `point` sends $m$ to $i(m)x$. The character is restricted
along $i$, is trivial on the fixed rational center of $M$, and the
level of $M$ is $i^{-1}(K)$ with volume one. This formulation allows
any such pair, in particular semi-standard pairs equipped with their
inherited levels as in LMW §2.9. It does not assert the existence of
integral models for arbitrary parabolic pairs.

`LeviLevelStatement` gives an ambient instance with identity chart
whenever the fixed-center condition holds. For every such Levi chart
the numerical bound (H1) of Waldspurger §4.4 passes to the Levi,
and the ambient twisted level cuts out precisely the Levi level.
Hence the source unit restricts to the Levi unit for both actions.
More generally, if two spherical tests agree on the chart, their
character-twisted right actions agree there. Indeed, writing
$n=\beta^{-1}m$ gives
$$
 \alpha^{-1}(i(m)x)=\alpha^{-1}(x)i(n).
$$
Both $x$ and $\alpha^{-1}(x)$ are in $K$, so bi-invariance and
triviality of $\omega$ on $K$ give the comparison. This is a
pointwise restriction identity. Parabolic constant terms include
additional integration over the unipotent radical.
