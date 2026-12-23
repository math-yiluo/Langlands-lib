# Coefficients on an orbit of branches

Let $B$ be a split marked fibre and $G=\operatorname{Gal}(K/k)\times\mu_n(K)$. The commuting actions from `DiagonalFibreAction` give a left action on $B$, written `FibrePoint.move`. For a system of generators with a linear deck action, the simultaneous action on one vector of coefficients is

$$C_{(\sigma,\xi)}(v)_i = \sum_l (M_\xi)_{il}\,\sigma(v_l).$$

The matrices have entries in $k$, so they commute with coefficient automorphisms. The matrix rule of `InvariantMatrix` reverses the order of multiplication. Commutativity of the deck group therefore gives $C_{gb}=C_g C_b$ as proved by `carry_mul`.

`Fits` requires that every element of the stabilizer of a point $o$ fix each proposed coefficient vector $v_j$. This is precisely the condition for prescribing these vectors at $o$ in the data of `DiagonalJetSections`. Indeed, `JetData.move` transports coefficients along the entire action since arithmetic Frobenius generates the Galois group. Applying this to the stabilizer gives necessity.

Conversely `Fits.replace` modifies any given system of data on the orbit of $o$. At $go$ put $C_g(v_j)$ for the coefficient of order $j$. This is independent of $g$ since $go=bo$ implies that $b^{-1}g$ fixes $o$. The multiplication rule gives equivariance on the orbit, and its complement is stable, so there the original data can be kept. In particular one can start with zero data. This construction is derived directly from the two actions and uses no division by an orbit size.
