# Averages of block coefficients over the archimedean block compacts

Fix a number field \(F\) with compact adele quotient, a block shape of
\(\mathrm{GL}_n\) with blocks of sizes \(d_j + 1\) (`cuspidalDatumShape d hd`),
and cuspidal realizations \(S_j\) of the blocks. Write \(M(\mathbb A)\) for the
adelic Levi subgroup of the block parabolic (`FullLevi`), \(K_j\) for the
archimedean standard compact subgroup of \(\mathrm{GL}_{d_j+1}\) and
\(K_B = \prod_j K_j\), with the product of the normalized Haar measures
\(dx\). The module shows that averaging a product of block coefficients over
\(K_B\) against a product of weights whose left translates span a
finite-dimensional space stays in one finite-dimensional space of products of
block coefficients, uniformly in an archimedean right translation.

## Single block

`exists_adelicTranslateSpan` restates
`generalLinearCuspidalCoefficientTranslateSpan` on adelic matrices. Let \(S\)
be a cuspidal realization of \(\mathrm{GL}_{r+1}\) trivial on the split centre,
\(v\) a realized vector and \(w\) a continuous weight on \(K_\infty\) whose left
translates span a finite-dimensional space (`finiteWeights`). Then there is a
finite-dimensional subspace \(E\) such that every archimedean point \(a\) has a
vector \(v' \in E\) with
\[
  v'(g) = \int_{K_\infty} w(\kappa)\, v(g\,\kappa a)\, d\kappa
  \qquad (g \in \mathrm{GL}_{r+1}(\mathbb A)).
\]
The proof transports the statement along `adelicHomeomorph`.

## Block compact points

`blockCompactLevi` is the homomorphism \(K_B \to M(\mathbb A)\) that places
\(x_j\) as an archimedean point in the \(j\)-th block. It is continuous
(`continuous_blockCompactLevi`). Its image embeds into the standard maximal
compact subgroup of \(\mathrm{GL}_n(\mathbb A)\)
(`leviEmbedding_blockCompactLevi_mem`): the block diagonal matrix of unitary
blocks is unitary at every archimedean place, and its finite part is \(1\).
The half modulus of the block parabolic is therefore trivial on it
(`leviHalfCharacter_blockCompactLevi`).

## Products of block coefficients

`blockCoefficientProduct S v` is the function
\(m \mapsto \prod_j v_j(m_j)\) on \(M(\mathbb A)\) for a tuple of block vectors
\(v_j \in S_j\). `blockCoefficientSpan S` is the span of all these functions.
It is the space in which `IsCuspidalDatumSection` requires the Levi slices of
a section to lie. Its elements are continuous
(`continuous_of_mem_blockCoefficientSpan`). Every finite-dimensional subspace
lies in the span of the products of finitely many tuples
(`exists_finset_le_span_blockCoefficientProduct`).

`finiteDimensional_span_range_multilinearMap` is an auxiliary fact. The values
of a multilinear map on finite-dimensional spaces span a finite-dimensional
space: expanding each argument in a basis writes every value as a combination
of the values at tuples of basis vectors.

## Averages

For a continuous weight \(\beta\) on \(K_B\), a function \(s\) on
\(M(\mathbb A)\) and \(l \in M(\mathbb A)\), `blockCompactAverage β s l` is
\[
  m \mapsto \int_{K_B} \beta(x)\, s(m\, x\, l)\, dx .
\]
It is additive and homogeneous in \(\beta\) and in continuous \(s\)
(`blockCompactAverage_add_left`, `blockCompactAverage_smul_left`,
`blockCompactAverage_add_right`, `blockCompactAverage_smul_right` and the
corresponding zero lemmas). The integrand is integrable because it is
continuous on the compact space \(K_B\) (`integrable_blockCompactAverage`).

`BlockCompactAverageSpanStatement F d hd S` is the main statement. Assume each
\(S_j\) is trivial on the split centre. Let \(Z\) be a finite set of tuples of
block vectors, \(b\) a finite Levi point, and \(\beta\) an element of the span
of products \(x \mapsto \prod_j u_j(x_j)\) of weights \(u_j\) with
finite-dimensional left translation orbits (`productWeightSpan`). Then there is
a finite-dimensional subspace \(T\) of `blockCoefficientSpan S` containing
`blockCompactAverage β s (c, b)` for every \(s\) in the span of the products of
the tuples in \(Z\) and every archimedean Levi point
\(c = (c_j)_j\). `blockCompactAverageSpan` proves it.

## Proof

For one product weight \(\beta = \prod_j u_j\) and one tuple \(f \in Z\)
(`exists_blockCompactAverage_productWeight_span`), the identity
\(x_j \cdot (c_j, b_j) = b_j \cdot x_j c_j\) between archimedean and finite
adelic points, together with Fubini for products of functions of separate
variables (`integral_fintype_prod_eq_prod`), gives
\[
  \int_{K_B} \prod_j u_j(x_j)\, f_j\bigl(m_j x_j (c_j, b_j)\bigr)\, dx
  = \prod_j \int_{K_j} u_j(y)\, f_j\bigl(m_j b_j\, y c_j\bigr)\, dy
  = \prod_j v'_j(m_j b_j).
\]
Here \(v'_j\) lies in the finite-dimensional space \(E_j(f_j)\) given by the
single-block result applied to \(f_j\), \(u_j\) and \(c_j\). The right side is
the product of the coefficients of the finite translates \(b_j \cdot v'_j\).
So it is a value of the multilinear map
\((e_j)_j \mapsto \prod_j (b_j \cdot e_j)\) on the finite-dimensional spaces
\(\sum_{f \in Z} E_j(f_j)\), whose values span a finite-dimensional space \(T\).
Two span inductions then pass to combinations \(s\) of the products of the
tuples in \(Z\) and to combinations \(\beta\) of product weights. They use the
additivity lemmas and replace \(T\) by a finite sum of such spaces.

The construction is meant for the Levi slices of compact averages of sections
of a cuspidal datum. Such slices form a finite-dimensional space stable under
right translation by \(K_B\). By `Langlands.CompactProductWeights`, one weight
in `productWeightSpan` reproduces every slice in that space, and each
reproduced slice is an average of the kind treated here.
