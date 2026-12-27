# Counting quotients for forms of affine Springer actions

`SpringerFormQuotientStatement` derives a finite-field version of the
local geometry in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§3.2–3.4, pp. 40–43, for use with Hypothesis 8.1.9, p. 138.

Over a finite field $k$, pull back a section with `SectionSymmetry` along
a disc parameter. Assume that the group on the disc is reductive and that
the scheme carrying the original action is affine over the base. Over the
algebraic closure, require a natural isomorphism of the Picard and Springer
functors respecting the action, with the split comparison at a generically
regular semisimple parameter in good characteristic. This is an explicit
hypothesis on the action over all algebras over the algebraic closure.

The Springer functor is closed in the Grassmannian on affine tests and has
projective stages of finite type. The Picard functor has finite type stages.
Both have scheme reductions over $k$ giving bijections on reduced algebras.
The Springer reduction $U$ is separated. The Picard reduction is a commutative
group scheme $J$ acting on $U$. The point maps respect multiplication and
the action on arbitrary test algebras.

The geometric component group of $J$ is finitely generated. The action has
quasi-compact geometric stabilizers and finite type lattice quotients. For
some discrete subgroup whose geometric points form a Frobenius-stable
component lattice, the fppf orbit quotient of $U$ is a proper reduced scheme
over $k$, with étale surjective quotient map. Proposition 3.4.1 also addresses
projectivity for a prescribed lift of the maximal free quotient. That stronger
conclusion is outside this statement.
