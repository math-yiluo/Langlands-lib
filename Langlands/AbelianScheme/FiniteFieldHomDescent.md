# Finite field descent of abelian homomorphisms

`Langlands.AbelianScheme.HasFiniteFieldHomModel f s` says that a
homomorphism between the \(k\)-base changes of two abelian schemes
over \(F\) descends to an intermediate finite field containing the
finite set \(s\). The comparison to \(f\) uses the canonical
isomorphisms from direct to successive base change.
The lemma `intermediateFieldBaseChangeIso_naturality` shows that
these comparisons commute with the base change of a homomorphism
over \(F\).

`exists_finiteFieldHomModel` proves the assertion when \(F\) is finite
and \(k/F\) is algebraic. Finite-presentation descent first gives an
underlying scheme morphism over a finitely generated \(F\)-subalgebra
of \(k\) containing \(s\). That subalgebra is a field by algebraicity,
and is finite over \(F\) because its generators are integral. Its
scheme morphism preserves the group law because its pullback to \(k\)
agrees with the given homomorphism and field base change is faithful
and monoidal.

Together with finite-field models of the underlying abelian schemes,
this is the descent of a homomorphism used when passing to genuine
Frobenius over a finite field in Kottwitz, *Points on some Shimura
varieties over finite fields*, §10, Lemmas 10.6–10.7, pp. 405–406.
[Published article](https://doi.org/10.2307/2152772)
