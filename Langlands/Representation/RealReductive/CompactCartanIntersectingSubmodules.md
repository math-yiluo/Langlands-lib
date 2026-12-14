# Intersection of submodules under detecting shifts

`HasIntersectingSubmodules` says that any two nonzero subspaces stable
under both the compact and Lie actions have nonzero intersection.
`intersectingSubmodules_of_shifts` proves this for a module $X$ of a
connected real reductive group with compact Cartan, under the following
condition. For each height bound $H$ one can choose a finite dimensional
cyclic highest weight factor $F$ of weight $\mu$ and an admissible module
$Y$ with the shifted infinitesimal character and lowest compact highest
weight $b(\lambda+\mu)$ of multiplicity one, with support above it by
positive root sums. The projection from $X\otimes F$ onto $Y$ must detect
nonzero vectors, and the shifted parameter must satisfy `ForcesBottomWeight`
for the bound $H$.

Choose one compact highest vector in each of two nonzero stable subspaces
$S,T$. Use the larger of their heights minus the height of $b(\lambda)$
as the bound. Write $p$ for the resulting projection and $s$ for its
section. For $S$, the kernel of
$$Y\xrightarrow{s} X\otimes F\longrightarrow (X/S)\otimes F$$
is stable. It contains every $p(x\otimes f)$ with $x\in S$ because $sp$
is the action of a central element, which commutes with the quotient map.
By detection and `projectedHeightBound`, this kernel contains a nonzero
compact highest vector at height at most $H$ above the shifted bottom.
Applying `bottomWeight_le_range_of_forced` to the kernel inclusion now
puts the entire bottom line in this kernel.

For any nonzero vector $y$ on this line, all right-basis coefficients of
$s(y)$ therefore lie in $S$. The same argument for $T$ puts them in $T$.
Since $ps(y)=y$, at least one such coefficient is nonzero.
