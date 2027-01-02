# Proof of the construction from the twisted centre

`endoscopicSpace` proves `EndoscopicSpaceStatement`. The central restriction
kills every $z/(α z)$ by twist invariance. `factor` applies the universal
property of the group quotient to give the homomorphism on coinvariants.

Choose a pinned origin by `exists_fibre`. Its class torsor `classSpace`
acts on representatives by central translation, by `class_left`. The
corrected Galois permutations come from `centreGalois`. To compute a
permutation on the translate of an origin $x$ by $z$, choose the same
pinning correction $v$ for both representatives. In the group product
$v σ(z) σ(x) α(v)^{-1}$ the central element $σ(z)$ moves past $v$.
Thus the two corrected origins differ by translation by $σ(z)$. Passing
to classes gives `translate_galois` for every permissible correction.

Each coinvariant has a central representative. The preceding calculation
and equivariance of the original homomorphism give exactly `Compatible`
for the coefficient action `rationalConjugateAction F k H` on the target
and the permutations of the twisted centre. The proof constructs the two-sided action using
`CentralProduct.spaceAt` and the diagonal action using `CentralProduct.action`.
Their multiplication rules, the inner adjoints, compatibility with descent
and the fixed-point equation follow from the corresponding results of
`CentralProductProof`.
