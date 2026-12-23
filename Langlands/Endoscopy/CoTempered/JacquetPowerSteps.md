# Jacquet induction using powers on the source packet

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§7.4–7.5,
pp. 129–132, use the derivatives of a given tempered packet member. In
the notation of Lemma 7.2.3 the chain runs from $d=2x+1$ to $t=2y+1$.
The full bottom order $m$ in case (a) is followed by $(t-d)/2$ steps of
order one. Case (b) uses the penultimate order $m-1$ and stops there.

The internal construction here uses `StarPowerRow`. Its table supplies the
top derivative and the previous derivative rule. The argument requires no
factorial divisibility on unrelated irreducible classes. In particular,
`Word` is indexed by the row with these table properties and by the
`JacquetField` for the retained presentation. It records a representation
on the chain's line, the actual negative run with its permutation, and the
packing of Appendix C.5, pp. 177–178. In good type it also requires the
comparison rows and line data for selections, including the product
comparison in the odd case when the GL line is absent. These are
hypotheses on the representation data.

`Word.induction` obtains the common action of the duality permutation from
the two occurrences. It transports the tempered block labels to the
chosen table. The criterion and, in case (b), the odd predecessor rule
allow `Packing.recoveryA` or `Packing.recoveryB` to recover the standard
data. Vanishing outside the parameter is used at the source and along
the specified ascent or at the predecessor. `JacquetTail.compareA` and
`JacquetTail.compareB` use this recovery to identify the ordinary tails,
giving the remaining comparison in `JacquetInduction`.

`recursion` assumes the induction rules, standard range, good parity of
the original ordinary key, the infinitesimal identity, label support,
vanishing outside the parameter on the table and family and determinant
compatibility at the derivatives. It uses a field and a word at each
retained smaller presentation. In (a) it recovers the original ordinary
shape from the Weil labels and the infinitesimal identity. When no
smaller presentation exists, `JacquetRetained.restoreA` forces Arthur
length one and empty residual parameter, where `recursion` takes a
`JacquetEndpoint.Boundary`. In (b) `JacquetRetained.restoreB` supplies a
smaller presentation because a bottom block survives. The conclusion is
`JacquetRecursion` for the very same table and swap.

`boundary` supplies the exceptional input from `Packed` on the identity
presentation. The assignment and the empty parameter give a target with
the prescribed occurrence and duality by `JacquetEndpoint.wholeTarget`.
The chain has $d=t=2$. Packing recovery with bottom order $m$ and no
further steps identifies the original multisegment as the sum of the
removed string and the specified remainder. This gives the necessary
inclusion, while the original infinitesimal identity identifies the line.
The same-type comparison, when applicable, is part of `Packed`.
