# The weighted diagonal sum

`virtualAverage` proves `VirtualAverageStatement` using the symmetric form
$$
B(x,y)=\tau(x\sigma(y))+\tau(y\sigma(x)).
$$
Reversal of products gives $B(xa,y)=B(y\sigma(a),x)$. Choose an orthogonal
basis $b_i$ by `LinearMap.BilinForm.exists_orthogonal_basis`. Each diagonal
value is positive, so take $c_i=B(b_i,b_i)^{-1}$. Pairing the basis expansion
of $x$ with $b_i$ leaves only the diagonal term and gives the coordinate
$c_i B(x,b_i)$.

Expand $b_j a$ in the first argument of $T$ on the left and $b_i\sigma(a)$
in the second argument on the right. After exchanging summation indices,
the coefficients of $T(b_i,b_j)$ are $c_j c_i B(b_j a,b_i)$ and
$c_i c_j B(b_i\sigma(a),b_j)$. The adjunction identity equates them.
