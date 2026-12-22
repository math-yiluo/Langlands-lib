# Ordinary upper bound for a proper direct image

The proof of Theorem 7.3.1 in Ngô, *Le lemme fondamental pour les algèbres de Lie*, p. 115, uses cohomological amplitude to deduce $n-\dim Z\le 2d$ from the nonvanishing contributed by a support. `ProperCeilingStatement` supplies the ordinary sheaf bound needed for that implication.

Take a proper morphism $f:M\to S$ of separated schemes of finite type over a field of positive characteristic different from $\ell$. Suppose the Krull dimension of every residue-field fibre is at most $d$. The witness `PushStable` permits restriction of the derived direct image to bounded constructible complexes. For the tensor unit in degree zero put $A=Rf_*\mathbf1_M$. Then for $i>2d$ both $\mathcal H^i A$ and $\mathcal H^i(b^*A)$ vanish, for every scheme morphism $b:T\to S$. This is `OrdinaryCeiling` for both complexes.

In particular the second conclusion applies to the projection from the geometric base used in `ProjectiveSupportStatement`. No smoothness of the fibres, group action or purity is required for this bound. Extending the conclusion to a stack presentation requires a comparison with the indicated direct image or a separate argument.
