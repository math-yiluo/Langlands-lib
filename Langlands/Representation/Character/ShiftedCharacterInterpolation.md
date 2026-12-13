# Interpolation of multiplicative characters on a translated submonoid

Labesse (1990), Proposition 9, pp. 527–528, uses linear independence of
characters to compare coefficients in two trace expansions. For regular
elementary functions, only evaluations inside a strict cone are available.
This statement isolates an algebraic form of the independence needed there.

Let $C$ be a submonoid of $T$ such that each $x\in T$ has some $y\in C$
with $yx\in C$. For example, take the nonnegative integers inside the additive
integers and shift by one to test on positive integers. Fix $z\in T$ and a
field $K$. For every assignment $\varphi$ of a scalar to each character
$\chi:T\to K^\times$, there is a $K$-linear functional on all functions
$C\to K$ that takes $t\mapsto\chi(zt)$ to $\varphi(\chi)$. The functional is
algebraic, with no continuity requirement. An assignment supported on a single
character extracts the total coefficient of that character in a finite sum.

This formulation derives from Dedekind's independence lemma
(`linearIndependent_monoidHom` in Mathlib). Values at $y$ and $yx$ determine
those at $x$, so restriction to $C$ separates characters. Translation rescales
each restricted character by the unit $\chi(z)$.
