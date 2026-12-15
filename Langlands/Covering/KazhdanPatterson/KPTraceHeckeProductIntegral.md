# The covering tensor integral and products of Hecke operators

`kpTraceCornerTest` extracts the Schwartz–Bruhat test from the compact-open
corner used in `kpHeckeProduct`. `kpTraceWordTest` uses the same letters as
`kpDiscreteWordOperator`, including the involution when the flag is true.

Suppose the local homomorphisms into the adelic cover are continuous and
factor through the given maps into the corresponding local covers. Let the
original tensor be genuine for one common character, continuous and compactly
supported. If an operator acts by its split and centrally weighted integral
on the automorphic quotient, `kpHeckeProduct.integral` describes the result
of composing on the left with the ordered Hecke product. It is the integral
for the tensor with the indicated local tests inserted, with unchanged split
normalization and central weight.

The proof uses `kpTraceInsertWordAt.tensor` and `kpTraceInsertWord.integral`.
The action of the split centre quotient is isometric by lifting elements to
the cover. Continuity of its orbits descends from
`continuous_kpL2RightAction_orbit` by the quotient topology. The second
coordinate in `kpTraceCoverSplit_apply` is the quotient map, so the local
integrals are exactly those defining `kpLocalHeckeOperator`.

`kpDiscreteWordOperator.eq_of_integral` specializes to letters consisting
of a place index, a test index and a Boolean flag. Extensionality identifies
the composition with any bounded operator realizing the modified integral.
