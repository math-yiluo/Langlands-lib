# Radical translates of strongly regular parabolic elements

`StronglyRegularRadicalStatement` assumes `RationalRadicalConjugationStatement`.
Let $U\xrightarrow{j}P\xrightarrow{p}G$ be closed subgroup inclusions over a
field of characteristic zero. Here $G$ is the group of a component, $U$ is
unipotent and the pointwise image of $j$ is normal on all scheme tests.
Write $r=p\circ j$. For $t\in P(k)$ with $x=p(t)$ strongly regular in $G$,
each $u\in U(k)$ gives a unique $v\in U(k)$ such that
\[
 r(v)x r(v)^{-1} = x r(u).
\]
Strong regularity includes the condition that the **full** centralizer
of $x$ is a torus.

The second part also assumes `UnipotentRadicalCellsStatement`. Take a rational
parabolic with Levi in a global component and the domain of the height map
specified by a global central torus and a finite set of places containing all
infinite places. Let $x$ belong to the intersection of the parabolic image
with this domain, and suppose every local component of $x$ is strongly
regular in the corresponding ambient group. For every $u$ in the radical
subgroup of the domain, $xu$ is conjugate to $x$ in the domain. There is a
unique conjugator in that radical subgroup carrying $x$ to $xu$.

This is a derived step toward ordinary induction as in Arthur, *A stable
trace formula. I. General expansions*, §1, p. 22, (1.7). It uses the
triviality of a unipotent subgroup of a torus and applies the rational
conjugation criterion place by place. At such an element the orbit condition
in `LeviInduction.Integration.OrbitMatch` holds everywhere on the radical
when the target lift is the image of the source lift. Comparing the measures
on these orbits is a separate question.
