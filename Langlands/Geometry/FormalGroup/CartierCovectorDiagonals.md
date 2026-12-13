# Diagonal expansion of a covector matrix

Let $k$ be a perfect field of characteristic $p$. Suppose a matrix $a$ over $k$ has a bound $m$ such that $a(i,j)=0$ whenever both indices are at least $m$. In the series ring cut off at exponent $p$, set
$$
 t_i(c)=cX^{1/p^i}.
$$
These monomials satisfy $t_0(c)^p=0$ and $t_{i+1}(c)^p=t_i(c^p)$, by the multiplication formula. In particular every $t_i(c)$ is nilpotent.

The covector `ray p a m i j` has entry $t_{i+l}(a(i+l,j+l))$ in position $j+l$ for $l\ge 0$, and zero before position $j$. The definition uses a block of length $m$. The vanishing condition ensures this finite description gives the indicated entries for all $l$, independently of the choice of bound.

`Expands p a z` means that $z$ is the sum of the two limits of diagonal partial sums, starting respectively at $(i,0)$ for $i\ge 0$ and $(0,j)$ for $j\ge 1$. The limits are witnessed separately by full covectors over the family ring. `Expands.unique` follows by comparing each diagonal via its entry formula and using uniqueness of the two limits.

`expands_exists` assumes `WittSumsStatement p k`. For the first limit the covectors are supported in a single finite window. In each fixed position the exponents strictly decrease as $i$ grows, so `moving` represents these terms with limit zero and `converges_partialSums` applies. For the second limit, interchange the two finite summations at each stage. The result is a sum of $m$ growing blocks, one for each row $i<m$. Every entry of row $i$ has the fixed nilpotent factor $t_i(1)$, so `converges_block` and `converges_sum` apply.

This is an auxiliary presentation of the fractional monomial sums motivated by Fontaine, *Groupes p-divisibles sur les corps locaux*, Chapter III, §5.2, pp. 155–157. The vanishing condition matches `CartierDual.entry_vanish` for primitive covectors annihilated by $p^m$.
