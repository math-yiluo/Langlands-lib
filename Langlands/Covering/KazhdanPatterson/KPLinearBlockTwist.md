# Ordinary block twists in the continuous trace

`KPLinearBlockTwist F r E` gives local data on the linear side of the comparison. Over the $p$-adic field $F$, take spherical representations $\sigma_i$ of ranks $d_i=n_i+1$ summing to $r+1$, with spectra $s_i$. Let $q>1$ and let $L$ be a nonzero real linear map from $E$ to the hyperplane of $t$ satisfying $\sum_i d_i t_i=0$. Each block is twisted on its determinant by the unramified character with value

$$u_i(x)=\exp(-\mathrm i\log(q)(Lx)_i)$$

at a uniformizer. Here $q$ is a scale for the parameters and need not be specified by the field. The `spectrum` is the multiset sum of $u_i(x)s_i$. With one interval of length one per block, `IsKPIntervalTwist.of_blocks` proves `interval` for this family.

`Generates x π` asks for a smooth subquotient of the normalized product induction of the twisted blocks whose intertwiner images have dense linear span in the representation $\pi$. For a unitary representation with continuous orbits on a Hilbert space, `Generates.scalar` proves the action of every standard spherical test on the smooth fixed space. The smooth subquotient has the prescribed scalar by `UnramifiedTwistHecke.cornerAction_of_isSubquotientOf_twistedProductInduced_eq_twistedBlockSpectrum`. `IsKPGeneratedBy.scalar` then transfers the scalar to $\pi$.

`KPDiffuseWordExpansion.of_linear_twists` treats a countable series of additive Haar integrals of traces of $B Y_{\ell} A$, where $Y_{\ell}$ uses the standard spherical tests at the good finite places of a number field and their involutions. Assume continuous unitary actions generated almost everywhere by these local models, and almost everywhere spherical range for $A$. The null sets can depend on the place. Countability of finite places gives a simultaneous full measure set for each family. The local scalar result and `interval` give the parameter hypotheses of `of_corner_series`. Thus the series gives a diffuse expansion at each good place if $BA$ is almost everywhere trace class with integrable traces whose absolute integrals are summable. The result does not establish that a particular global trace has this integral presentation.
