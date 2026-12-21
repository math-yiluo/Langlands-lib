# A common exponential factor for reflected height tests

The one-variable estimate `heightAverage_le` bounds the exponential mean
at $w$ by $\exp(\max(\operatorname{Re}w,0))$. For a product of means,
write $y_i$ for the real parts of the arguments. Multiplying by an
exponential of modulus $\exp(K y\cdot r)$ gives the exponent bound

$$\mathrm{heightTilt}(r,y,K)=K y\cdot r + \sum_i \max(y_i,0).$$

`exists_heightTilt` chooses a single $K$ making this expression uniformly
bounded above for $y=v+T(v-r)$, $T\ge 0$, and $v$ equal to $r$ or a
permutation of $-r$. In fact, $v$ and $r$ have the same squared Euclidean
length, so $(v-r)\cdot r=-\tfrac12\sum_i(v_i-r_i)^2$. This is strictly
negative unless $v=r$. For each $v$, sufficiently large $K$ therefore
makes the expression nonpositive on $v-r$. The expression is subadditive
and positively homogeneous in $y$. Finiteness of the permutations gives
common bounds for the thresholds and the values at $v$.

`scaledHeightTilt s z T K` takes $r=\operatorname{Re}s$ and
$y=\operatorname{Re}(T(z-s))$. On the plane
$\operatorname{Re}z=(1+1/T)r$ with $T>0$, the two forms of $v$ above
give precisely these vectors $y$ for $z$ and for every permuted reflection
of $z$. This proves `exists_scaledHeightTilt` without any assumption on
$s$ or any restriction on the imaginary coordinates of the plane.
