# Recognizing an exterior algebra from a coproduct

`Langlands.Algebra.ExteriorCoproductStatement` isolates a calculation with
the first two degrees of a cohomology ring. Let $F$ be a field of
characteristic zero, $V$ a finite dimensional $F$-vector space, and $A,S$
associative unital $F$-algebras with $A$ finite dimensional. Suppose that
$p,q,\Delta:A\to S$ are algebra maps, and the linear isomorphism
$\kappa:A\otimes_F A\to S$ sends $x\otimes y$ to $p(x)q(y)$. Let
$\epsilon:A\to F$ be an algebra map and $e:S\to A$ a linear map with
$e(p(x)q(y))=\epsilon(x)y$ and $e\Delta=\mathrm{id}$.

For an algebra map $f:\bigwedge_F V\to A$ put $a(v)=f(\iota v)$ and
let $B$ be the span of the products $a(v)a(w)$. Fix linear maps
$P:A\to V$ and $Q:A\to A$, an element $L\in A$ and $n\ge 0$. Assume
all the following conditions.

* The $a(v)$ are primitive, so $\Delta a(v)=p(a(v))+q(a(v))$, and
  $P(a(v)x)=\epsilon(x)v$.
* For each $v,x$ there exists $y$ with $q(a(v))p(x)=p(y)q(a(v))$ and
  $P(y)=-P(x)$.
* We have $Q(Lx)=\epsilon(x)L$ and $Q(a(v)x)\in B$.
* The element $q(L)$ commutes with each $p(x)$, and
  $\Delta L-p(L)-q(L)$ lies in the span of the $p(a(v))q(a(w))$.
* The power $L^n$ is nonzero and $L^n x=\epsilon(x)L^n$ for every $x$.

Then **$L\in B$ and $f$ is bijective**.

This criterion is derived for the exterior algebra calculation associated
with Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.3 and
Proposition 7.5.1, pp. 118 and 122. The motivating maps are pullback by
the two projections and by multiplication on a group. In connected
nonnegatively graded cohomology, the degree-one and degree-two projections
motivate $P,Q$, and changing the signs of odd components gives the
interchange condition. The role of $L$ is that of a hyperplane class.
Extracting first-factor coefficients supplies contractions, while a
functional detecting $L$ modulo $B$ would yield a commutator of trace
equal to the dimension of $A$. The statement is purely algebraic and
requires only the displayed identities.
