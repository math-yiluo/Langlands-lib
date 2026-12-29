# A common finite level for projected convolutions

The test spaces and character comparison of Arthur, *A stable trace formula I*, §3, pp. 38–39, and §6, pp. 88–89, (6.6), motivate this verification of the finite part of `LevelRegularity.Regular`.

`mixed` restricts the place family `Factors.atPlace` to the chosen level $V$. At the finite places its test functions are Schwartz–Bruhat functions. At the infinite places it uses the compactly supported smooth functions with finite right compact translation span of the given real reductive realizations.

Fix an outer tuple $j$ and write $f_j$ for the product of the involuted kernels restricted to the local height domain. The rightmost factor $f_j^*$ in $(f_j*b)*f_j^*$ is exactly the product of the original kernels by `right_kernel`. For `finite_regular` assume the individual finite kernels are locally constant. Each has an open two-sided stabilizer by compact support. Pull these stabilizers back through the finite component maps and intersect over the finitely many places. Infinite components of a finite insertion are trivial.

For every finite element in this neighbourhood whose level coordinates lie in the local height domain, $f_j^*$ is invariant on the right by those coordinates. In the convolution integral this only changes the argument of $f_j^*$ by that same right translation. Central projection also preserves this identity since it integrates left translates. The neighbourhood works for every continuous compactly supported $b$ and every evaluation point.

`mixed_finite` supplies local constancy from the Schwartz–Bruhat factors. The infinite slice condition is separate.
