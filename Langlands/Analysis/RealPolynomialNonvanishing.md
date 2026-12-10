# Real points of complex polynomial nonvanishing loci

`dense_realPolynomialNonvanishing` states that a nonzero complex multivariate polynomial is nonzero on a dense subset of the space of real coordinate vectors with its product topology.

`MvPolynomial.funext_set` gives a real point \(b\) where the polynomial is nonzero, since the real numbers form an infinite subset of the complex numbers. For any real point \(a\), substituting the line \(a+t(b-a)\) gives a nonzero complex univariate polynomial by evaluation at \(t=1\). Its finite root set excludes at most finitely many real parameters. Their complement is dense, so continuity of the line puts \(a\) in the closure of the real nonvanishing locus.

This elementary polynomial fact allows the direction in a real split chamber to be chosen so that a nonzero homogeneous part of a coefficient polynomial survives restriction to the ray.
