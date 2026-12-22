# Uniform stability of integral conjugates

Let \(B\) be a smooth integral model of a smooth connected affine group
over a local field \(F\). Let \(x\) have toral centralizer. Suppose a
linear map \(f\) on the toral parameters over \(F^{\rm sep}\) takes \(X\)
to the extension of \(x\), and all its values commute with \(f(X)\).

`LocalModel.toral_stability` gives a precision \(N\) valid for every
finite unramified stage \(K\). Suppose \(Z-X\) satisfies `ToralJet F N`
and \(y\) over \(K\) realizes \(f(Z)\). Here `RealizesVector` compares
the two vectors in \(K^{\rm sep}\) using the chosen identification of
separable closures. Then `SameIntegralLocus` holds for \(x,y\). For
each \(g\in G(K)\), the conjugate of \(x_K\) by \(g\) is in the extended
Lie lattice if and only if the conjugate of \(y\) by the same \(g\) is.

The proof combines two uniform bounds. First choose a uniformizer
power \(s\) by `uniform_lattice_pow` so that adding any \(s\)-multiple
of an integral vector commuting with \(x_K\) preserves this locus.
Apply `toral_lattice_bound` to \(s^{-1} f\) to choose \(N\).
Realization respects subtraction and multiplication by \(F\)-scalars,
so this second bound puts \(s^{-1}(y-x_K)\) in the lattice.
Functoriality of the bracket and injectivity of extension to the upper
closure give \([x_K,y]=0\). Bilinearity and alternation now show that
the scaled difference commutes with \(x_K\), as required for the first
bound.
