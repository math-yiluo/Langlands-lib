# Scalar correction at a finite place of a Levi block

Let the block rank be $m=r+1$ and the covering degree be $n$. The subgroup of the local cover defined by $\det g\in (K_v^\times)^n$ is open. `finitePowerOpen` obtains it by taking the preimage of `determinantPowerOpenSubgroup` under the continuous projection of the cover.

For a lift $x$ of $g$, `localCorrection` takes the preferred section over the scalar matrix with scalar $(\det g)^b$, where $a,b$ are the Bézout coefficients for $n,m$. By `local_scalar_commute` this lift commutes with the determinant-power subgroup. When $n,m$ are coprime, `IsKPLeviPowerMap.correction` gives
$$
(\det g)^{na}=\det g\,((\det g)^b)^{-m}.
$$
Thus multiplying $x$ on the left by the inverse correction puts it in the subgroup. This proves `localFinitePower_factor`.

If $x$ is in the lifted distinguished level at a tame place, the determinant is a unit. The scalar matrix is therefore integral with integral inverse, and its section has trivial coefficient. At the other finite places the distinguished level projects to the identity, so the correction there is the identity too. This gives `localFinitePower_levelCorrection`, the level factorization used by `HasModelMap.scalar_restrict`.
