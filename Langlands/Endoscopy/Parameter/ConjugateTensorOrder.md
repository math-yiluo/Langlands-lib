# Order of a conjugate tensor product

In the quadratic case of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, Proposition 4.5.2, one argument in each tensor product is conjugated. For two nonarchimedean GL L-parameters $\phi$ and $\chi$, `QuadraticWeilLift.conjugateTensorOrder` takes the signed order at one of the Artin L-factor of $\phi\otimes{}^c\chi$. Here $c(x)=w^{-1}xw$ for a lift $w$ of the nontrivial coset, acting on the Weil variable alone. The conjugate remains an L-parameter by continuity of this action and equality of the restrictions to the Deligne factor.

The following invariances are deductions for the order occurring in the gamma comparison of Lemma 1.7.3.

* `artinOrder_tensor_comm` uses the flip bijection of the two product bases to exchange untwisted factors. Commutativity of complex multiplication matches the entries of the two Kronecker products.
* `conjugateTensorOrder_comm` first precomposes the entire tensor by $c$, which preserves the order by `artinOrder_conjugate`. After the flip the first factor is conjugated twice. The matrix $\chi(w^2,1)$ intertwines this action with $\chi$ because $c^2(x)=w^{-2}xw^2$.
* `conjugateTensorOrder_lift` writes a second lift as $wa$ with $a$ in the fixing subgroup. The matrix $\chi(a,1)$ on the second tensor factor intertwines the new action with the old one.

The two dimensions are arbitrary. The statements require neither a parity assumption nor equality of the modified gamma functions.
