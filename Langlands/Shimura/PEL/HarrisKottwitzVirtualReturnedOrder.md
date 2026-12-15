# Component orders of the two factors in the regular field

Write $M=K[\gamma]$, and let $L$ be the imaginary quadratic field mapping into $K$. For the chosen embedding of $L$ into the Witt fraction field, `WittQuadratic.fieldOrder` takes the order of the norm of an element of $J\otimes_{\mathbb Q}M$ on that component. `componentNormOver` allows the rational algebra structure on $M$ to come from its inclusion in the division algebra. Uniqueness of the rational algebra structure gives `sectionNorm_subfield_over` from the maximal subfield norm formula.

Regularity identifies the minimal polynomial with the reduced characteristic polynomial of degree $n$, hence $[M:K]=n$ (`regular_field_degree`). This proves that the component order agrees with the section order after inclusion (`fieldOrder_eq`).

Let $u,v$ denote the Frobenius and pairing factors of `VirtualWitt.ReturnedFactors` and $H$ the sum of the cocharacter multiplicities over the chosen section. Under the cocharacter, compatible embedding and even degree hypotheses of `WittQuadratic.returned_order`, `returned_field_order` gives

* $o(u)=-H$ if Frobenius fixes the embedding of $L$,
* $o(u)+H+o(v)\in 2\mathbb Z$ otherwise.

Here $o$ is `fieldOrder`. The proof substitutes the two defining equations into the section order calculation. This expresses the local parity relation using only the factors acting on the regular field.
