# Upper vanishing and the Blattner spectrum

For the compact quotient basis attached to the opposite chamber, `CompactRootLifts.conjugateLift` conjugates the lifted root vectors in the ambient complex Lie algebra. The roots are imaginary on the compact Cartan, so conjugation negates their weights. One-dimensionality identifies each conjugated lift with a nonzero multiple of an ordered root basis vector. The lifts positive for the opposite chamber therefore give precisely the degree-raising terms on the ordered monomial basis.

For an imaginary dominant parameter, `exists_compactVermaDual` transposes these supports to give the degree-lowering entries of the original lifts on the dual basis. Negation preserves the count $q$ of positive compact roots. Since the compact quotient has dimension at most $2q$, for every $i>q$ its dimension is strictly less than $i+q$. Applying `hom_vanish_above` gives `lowestVerma_vanish_above` for every finite compact test module.

`Zuckerman.middleVermaModule_blattner` assumes that the positive system comes from the parameter and that $\lambda-\rho$ is analytically integral. These give dominance and imaginary values, respectively. Lower and upper vanishing give concentration in degree $q$. The alternating multiplicity calculation in `middleVermaModule_spectrum` then gives the Blattner spectrum of the middle module.
