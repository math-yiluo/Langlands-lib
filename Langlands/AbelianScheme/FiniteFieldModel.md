# Finite field models of abelian schemes

`Langlands.AbelianScheme.HasFiniteFieldModel F A s` says that the
abelian scheme \(A\) over an extension \(k/F\) is isomorphic to the
base change of an abelian scheme over a finite intermediate field
containing the specified finite set \(s\subseteq k\).

`exists_finiteFieldModel` proves the assertion when \(F\) is finite
and \(k/F\) is algebraic. Subalgebra descent gives a model over a
finitely generated subring of \(k\). The field obtained by adjoining
its generators and \(s\) to \(F\) is finite-dimensional over \(F\),
so it is finite. Base changing the model to this field and composing
the two pullbacks gives the required isomorphism.

This is the descent of the underlying abelian scheme used when
choosing a finite-field model in Kottwitz, *Points on some Shimura
varieties over finite fields*, §10, Lemmas 10.6–10.7, pp. 405–406.
[Published article](https://doi.org/10.2307/2152772)
