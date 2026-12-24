# Galois action at a regular toral lift

Let \(\rho\) be an action of \(\operatorname{Gal}(L/F)\) on the ambient
root datum, and let \(S\) be a set of roots. For a toral point \(X\)
with values in \(L\), a `ToralGaloisAction` is a representation \(a\)
on the character lattice satisfying

\[
  a_\sigma\in W_S\rho_\sigma,\qquad
  X(a_\sigma\chi)=\sigma(X(\chi)).
\]

These are the two conditions in `ToralChart` expressed directly on the
lattice. The representation here is an abstract group homomorphism.

Assume ambient regularity of \(X\) and invertibility of the ambient Weyl
order in \(L\). If two maps in \(W_S r\) and \(W_T r\) agree after
application of \(X\), cancel \(r\) by its surjectivity and apply
`weylPoint_unique` to the inverse Weyl elements. This proves `unique`
even for different sets of roots. In particular, `eq_of_evaluate`
identifies a proposed action at a single Galois element.

If \(S\) is stable, `ofCorrections` constructs the representation from
pointwise solutions. Choose one solution for each \(\sigma\). The product
of the solutions for \(\sigma\) and \(\tau\) lies in the correct coset
because \(\rho_\sigma\) normalizes \(W_S\) by `conj_mem_leviWeyl`.
The product has the required evaluation by two applications of the
pointwise condition. Uniqueness proves multiplicativity and also gives
the identity condition.

Finally, suppose \(\rho_\sigma=1\) and \(\sigma\) acts on the values
of \(X\) by an elliptic twist \(w\). The convention for `weylPoint`
gives \(\sigma(X(\chi))=X(w^{-1}\chi)\). Thus \(w\) has the required
evaluation for \(\sigma^{-1}\). By uniqueness, \(a_{\sigma^{-1}}=w\),
which proves `elliptic_of_twist`.
