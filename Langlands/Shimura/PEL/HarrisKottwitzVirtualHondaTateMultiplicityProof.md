# Comparing the two dimensions before cutting out a factor

`virtualMultiplicityOne` proves `VirtualMultiplicityOneStatement`. Choose a prime $\ell>p$. By `virtualAwaySplitting`, the centralizer $C$ becomes a matrix algebra over an algebraic closure of $\mathbb Q_\ell$ containing $M$. Its size $n$ is positive by faithfulness of the field action. The matrix chart gives $\dim_M C=n^2$.

On the geometric $\ell$-adic Tate space the centralizer comparison is full and the dimension is $2d$. One direction of `virtualEndRank` gives $2d=n[M:\mathbb Q]$. The reverse direction applied at $p$ shows that the assumed faithful realization also realizes all endomorphisms commuting with $M$. Thus `virtualLocalEnd` supplies the missing local matrix charts at $p$.

Combine these with all the away-from-$p$ charts by `virtualBrauer`. The resulting matrix isomorphism respects scalar matrices because the structural map of $C$ is $\rho$. Its inverse, viewed over the rationals, is the input to `virtualScalarCommutant`, which cuts out a virtual summand with the required scalar commutant.
