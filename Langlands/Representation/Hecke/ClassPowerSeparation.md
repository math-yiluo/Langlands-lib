# Lifting invariant clopen tests

`ClassClopen` describes clopen unions of conjugacy classes in a topological group. The property `HasClassSeparation R` requires each point of $R$ to have such a neighborhood contained in $R$ and to be separated by a clopen union of classes from every point outside its conjugacy class.

This is a topological criterion for the test functions in `LevelHeckeCutoffTrace`. Compact induction first allows one point to be separated from a compact set avoiding its class, by intersecting neighborhoods. A second compact induction, using unions, separates two compact sets with no conjugate pair between them, provided the first lies in $R$.

For `HasClassSeparation.powerLifts`, assume all powers of sufficiently large primes give injective power maps preserving $R$. Given an invariant clopen subset $V$ of $R$ that is clopen in the group, split a compact set $C$ into the parts inside and outside $V$. Their images under the power map are compact. No two elements in the respective images are conjugate, since taking powers commutes with conjugation and is injective. The indicator of a separating clopen union of classes therefore pulls back on $C$ to the indicator of $V$.
