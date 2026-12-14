# Spherical parameters of a rank-two Speh summand

`kpSpehPair F p z` specializes the normalized multiset in `GeneralLinearResidualSpehHeckeDataStatement` to a length-two string built from one parameter $z$. In order, the entries are the products of $z$ with the uniformizer values of the norm powers $1/2$ and $-1/2$ at the finite place $p$.

`kpRankTwoLocalResidual_of_speh` derives `KPRankTwoLocalResidualStatement` assuming the general Speh Hecke data statement in the smallest universe. For a noncuspidal irreducible summand the dimension constraint $m(d+1)=2$ with $m>1$ forces $m=2$ and $d=0$. Away from the finite exceptional set of the cuspidal presentation, write its single parameter as $z$. Expanding the multiset sum gives the pair above.

With $q$ the residue cardinality, the two twists have values $q^{-1/2}$ and $q^{1/2}$ by `NormPowerTwist.finiteUniformizerValue_normPower`. The first standard Hecke scalar is $\sqrt q$ times the sum of the two entries, hence $(q+1)z$. The top scalar is their product $z^2$. The top operator acts on spherical vectors by translation by the scalar uniformizer matrix, which preserves the inherited norm. Taking norms on a nonzero spherical eigenvector therefore gives $|z|^2=1$. This proves `KPHasMaximalFirstHecke` at each such place. The commutator conclusion follows by `kpLocalCommutatorsTrivial_of_maximal`.
