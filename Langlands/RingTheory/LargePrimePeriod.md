# Large prime periods in bounded rank

The elementary bound `largePrimePeriodBound k d` is the maximum of the characteristic of the finite field $k$ and $|k|^{d^2}$. These lemmas derive a uniform injectivity criterion for power maps, motivated by the need to distinguish conjugacy classes after powering over local fields.

Let $R$ be a principal ideal domain with a ring homomorphism to $k$. On a nonzero finite free $R$-module of rank at most $d$, the geometric sum of an endomorphism $C$ of length a prime $p$ above the bound cannot vanish. Indeed, vanishing implies $C^p=1$. Reduce its matrix in a basis to $k$. A nonidentity reduction would have order $p$, exceeding the cardinality of the entire matrix monoid. The identity reduction gives a geometric sum with nonzero diagonal entries $p$.

For `fixed_of_large_prime_period`, suppose $A^pv=v$ in a torsion-free module of rank at most $d$. The vector $w=Av-v$ has period dividing $p$ and is killed by the geometric sum. Its first $p$ iterates generate a stable submodule killed by the same sum. This submodule is finite free by the structure theorem over a principal ideal domain, so the preceding argument forces it to vanish. In particular $Av=v$.

Over the fraction field, restriction of scalars preserves rank. Induction therefore gives the same conclusion for period dividing $p^n$. In an algebra of dimension at most $d$ apply this to $z\mapsto xzy^{-1}$ for units $x,y$. The result `intertwine_of_large_prime_pow` says that $x^{p^n}z=zy^{p^n}$ implies $xz=zy$. Taking $z=1$ gives `injective_large_prime_pow` on the unit group.
