# Recovering ordinary product indices by interpolation

J. Arthur, *A stable trace formula I. General expansions*, §2,
pp. 30–32, uses products of indices when enlarging the set of places.
The following internal argument gives a sufficient criterion for
`OrdinaryProducts`, the assertion that each ordinary basis element
in a part containing an extended product has a product index with
the prescribed original part.

Fix an original part \(p\) and an enlarged part \(q\).
`TensorPart` assumes that tensor tests separate the distributions in
the enlarged space \(U_q\). Holding the added test fixed must give an
element of \(U_p\). For each \(d\in U_q\) there must be one finite
set \(K\) of added classes such that

* every ordinary product from \(p\) with an index in \(K\) lies in \(q\),
* for every original test \(f\), the partial evaluation
  \(g\mapsto d(f\otimes g)\) belongs to the span of the orbital
  functionals with indices in \(K\).

The same \(K\) must work for all \(f\) at this \(d\). The original
space and the full family of added classes can be infinite.

Assume independence of the added orbital functionals. For each index
in \(K\), the span of the other functionals is finite-dimensional
and misses the chosen one. Taking the double annihilator gives a
test vanishing on the others and, after rescaling, evaluating to one
at the chosen index. `interpolate_sum` proves the reconstruction
formula on the span by linearity.

`productMap` extends the product on the original ordinary basis
linearly to \(U_p\). `productMap_tensor` calculates its restriction
to tensors. `TensorPart.products` assumes an enlarged basis index is
missing from all products and takes its coordinate functional. All
the products with added index in \(K\) lie in \(U_q\) and in the
kernel of this coordinate. Apply the product maps to the original
partial evaluations obtained with the interpolating tests and sum
over \(K\). By reconstruction this sum agrees with the missing
basis element on tensors. Separation forces equality in \(U_q\),
contradicting its coordinate one. `ordinaryProducts_of_tensorParts`
applies the argument to the parts of the extended products.
