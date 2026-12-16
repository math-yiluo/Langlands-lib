# Coheight of a point in affine space with coordinates in blocks

`Langlands.AlgebraicGeometry.blockCoheight` proves `BlockCoheightStatement`
from `Langlands.AlgebraicGeometry.ConfigurationField`. Let $K$ be a field,
$J$ any coordinate set and $A_n$ the spectrum of the polynomial ring over
$K$ in the variables $X_{i,j}$ for $i\in\mathrm{Fin}(n)$ and $j\in J$.
Write $p_i$ for `blockProjection K J i`. For every point $z$ of $A_n$,

$$
\sum_{i\in\mathrm{Fin}(n)}\operatorname{coht}(p_i(z))\leq
\operatorname{coht}(z).
$$

The private lemma `block_isPushout` splits the variables of $A_{n+1}$
into block zero and the remaining $n$ blocks. Two ring maps out of the
corresponding polynomial rings that agree on $K$ extend to the joint ring
by `MvPolynomial.eval₂Hom`. The extension takes $X_{0,j}$ to the image
of $X_j$ under the first map and $X_{i+1,j}$ to the image of $X_{i,j}$
under the second. These values and the common map on coefficients determine
the extension uniquely. Applying `Spec` gives a pullback over $\operatorname{Spec} K$
with projections $p_0$ and $q:A_{n+1}\to A_n$.

The proof proceeds by induction on $n$. The empty sum is zero. For the
successor step, the second clause of `productCoheight` bounds
$\operatorname{coht}(p_0(z))+\operatorname{coht}(q(z))$ by
$\operatorname{coht}(z)$. The induction hypothesis at $q(z)$ bounds the
sum for the remaining blocks because `MvPolynomial.rename_rename` gives
$p_i\circ q=p_{i+1}$. Monotonicity of addition in the extended natural
numbers suffices even when some coheights are infinite.

This is the pointwise product estimate underlying the sum of local
codimension bounds in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
proof of Proposition 5.7.2, pp. 103–104, source
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The application to jets also needs local estimates, simultaneous evaluation
and control of the projection that forgets the marked points.
