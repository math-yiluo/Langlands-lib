# Descent to finite group invariants in long exact rows

`Langlands.LinearAlgebra.invariantsLocalization` proves
`Langlands.LinearAlgebra.InvariantsLocalizationStatement`. Over a field $K$
of characteristic zero, let
$$
 \cdots\to C_{i-1}\xrightarrow{\delta} A_i\xrightarrow{f} B_i
 \xrightarrow{g} C_i\xrightarrow{\delta} A_{i+1}\to\cdots
$$
and the primed row $(A',B',C')$ with maps $f',g',\delta'$ be long exact rows
(`LongExactRow`). Let $(a,b,c)$ be a map from the first row to the second
commuting with all arrows, and let a finite group $\Gamma$ act on
$A'_i,B'_i,C'_i$ by $\alpha_i,\beta_i,\gamma_i$, compatibly with
$f',g',\delta'$. Assume the image of each $b_i$ is fixed by $\Gamma$, and
that every $a_i$ and every $c_i$ is injective with image the subspace fixed
by $\Gamma$. Then every $b_i$ is injective with image the fixed subspace
of $B'_i$. No finite dimensionality is used.

## Averaging

`Langlands.LinearAlgebra.exists_fixed_preimage_of_equivariant` is the one
auxiliary lemma. Let $\Gamma$ be a finite group acting linearly on $K$-vector
spaces $M$ and $N$ by $\rho$ and $\sigma$, and let $T:M\to N$ be a linear map
with $\sigma(p)\circ T=T\circ\rho(p)$ for all $p\in\Gamma$. If $w\in N$ is
fixed by $\Gamma$ and $w=T(z)$, then
$$
 z'=|\Gamma|^{-1}\sum_{p\in\Gamma}\rho(p)z
$$
is fixed by $\Gamma$, since left multiplication by $q$ permutes the summands
of $\rho(q)z'$, and
$T(z')=|\Gamma|^{-1}\sum_{p}\sigma(p)w=|\Gamma|^{-1}\cdot|\Gamma|\,w=w$.
The scalar $|\Gamma|$ is nonzero in $K$ because $K$ has characteristic
zero. The lemma is applied to $T=\delta'$ and to $T=f'$; the hypotheses on
the action supply the equivariance.

## Injectivity of $b_i$

Let $x\in B_i$ with $b_i(x)=0$. Then $c_i(g(x))=g'(b_i(x))=0$, so
$g(x)=0$ by injectivity of $c_i$, and exactness at $B_i$ gives
$x=f(y)$ with $y\in A_i$. Now $f'(a_i(y))=b_i(f(y))=0$, so exactness of the
primed row at $A'_i$ gives $a_i(y)=\delta'(z)$ with $z\in C'_{i-1}$. The
vector $a_i(y)$ is fixed, because it lies in the image of $a_i$. Averaging
replaces $z$ by a fixed $z'$ with $\delta'(z')=a_i(y)$, and then
$z'=c_{i-1}(u)$ for some $u\in C_{i-1}$. Hence
$a_i(\delta(u))=\delta'(c_{i-1}(u))=a_i(y)$, so $\delta(u)=y$ by injectivity
of $a_i$, and $x=f(\delta(u))=0$ by exactness at $A_i$. In Lean the
connecting maps are indexed by $i-1$, $i$ and the proof `sub_add_cancel i 1`
of $(i-1)+1=i$.

## The image of $b_i$ is the fixed subspace

The image is fixed by hypothesis. Conversely, let $v\in B'_i$ be fixed.
Then $g'(v)$ is fixed, so $g'(v)=c_i(u)$ with $u\in C_i$. Since
$a_{i+1}(\delta(u))=\delta'(c_i(u))=\delta'(g'(v))=0$, injectivity of
$a_{i+1}$ gives $\delta(u)=0$, and exactness at $C_i$ gives $u=g(x)$ with
$x\in B_i$. Then $g'(v-b_i(x))=g'(v)-c_i(g(x))=0$, so
$v-b_i(x)=f'(y')$ with $y'\in A'_i$ by exactness of the primed row at
$B'_i$. The vector $v-b_i(x)$ is fixed, so averaging replaces $y'$ by a
fixed preimage, which equals $a_i(y)$ for some $y\in A_i$. Therefore
$v=b_i(x)+f'(a_i(y))=b_i(x)+b_i(f(y))=b_i(x+f(y))$.
