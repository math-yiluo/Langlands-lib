# Finite-field Frobenius under scalar extension

`AbelianScheme.baseChangedFieldFrobenius` is the pullback of the
cardinality-power Frobenius of an abelian scheme over a finite field
\(F\). It is an endomorphism over the extension field \(L\). The
lemma `baseChangedFieldFrobenius_pow_asHom` computes its powers by
pulling back powers over \(F\).

For finite \(L/F\) of degree \(d\), `baseChange_map_fieldFrobenius_pow`
identifies that pullback of the \(d\)-th power with the
\(\#L\)-power Frobenius over \(L\). On the projection to the original
abelian scheme the maps agree by naturality of absolute Frobenius
and \(\#L=(\#F)^d\). On the projection to \(\operatorname{Spec}L\)
they agree because both are defined over \(L\).

This comparison is used when enlarging the field of definition of
an abelian variety equipped with virtual Frobenius in Kottwitz,
*Points on some Shimura varieties over finite fields*, §10,
Lemmas 10.6–10.7, pp. 405–406.
[Published article](https://doi.org/10.2307/2152772)
