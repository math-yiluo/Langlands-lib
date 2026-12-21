# Closed rational Lie orbits with maximal torus centralizer

`RationalLie.TorusCentralizerClosedStatement` asks for closedness in the
module topology on the Lie algebra of a connected reductive group $G$
over a nonarchimedean local field $F$ of either characteristic. If the full
scheme centralizer of $X\in\operatorname{Lie}(G)(F)$ is represented by a
maximal torus $T\to G$, the assertion is that
\[
 \{\operatorname{Ad}(g)X\mid g\in G(F)\}
 \quad\text{is closed in }\operatorname{Lie}(G)(F).
\]
The ambient group is affine and locally of finite type. The hypothesis
uses `Lie.elementCentralizer` on test algebras, so it specifies the full
stabilizer scheme including its infinitesimal structure.

This is an auxiliary topological statement for regular semisimple orbital
integrals as in J.-L. Waldspurger, *Endoscopie et changement de
caractéristique. Intégrales orbitales pondérées*, §§5.2–5.3, pp. 1785–86.
In particular it supplies the closed-orbit hypothesis used to deduce
integrability for compact open tests from `CentralProjection.LieFactorsStatement`.
The formulation extends `RationalLie.ToralOrbitClosedStatement` by allowing
positive characteristic and dispensing with a separate discriminant condition.

The geometric reason for the formulation is that the vector is fixed by a
maximal torus, which gives closedness of the geometric orbit. Passing to an
individual rational class requires relative openness of rational orbits in
the rational locus of that geometric orbit. Smoothness of the stabilizer is
relevant here because the fibres of the orbit map become its translates over
an algebraic closure.
