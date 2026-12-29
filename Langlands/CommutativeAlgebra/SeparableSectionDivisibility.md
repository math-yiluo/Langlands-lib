# Detecting divisibility on integral sections

Let $F$ be a nonarchimedean local field, $K$ its separable closure,
and $O$ the valuation ring of $K$ for the extended valuation.
`Langlands.CommutativeAlgebra.SeparableSectionDivisibilityStatement`
asserts that for any smooth $O$-algebra $A$, any nonzero $d\in O$ and
any $a\in A$, the condition
\[
  d\mid x(a)\qquad\text{for every }O\text{-algebra map }x:A\longrightarrow O
\]
implies $a\in dA$.

This internal statement isolates the divisibility test that arises
when clearing a scalar denominator in an integral model. In particular,
if a regular function represented on the generic fibre by $a/d$ takes
integral values on all integral sections, the asserted divisibility
would give a representative in $A$. There is no discreteness assumption
on $O$. This module states the result.
