# Order comparison along embeddings of maximal unramified fields

Let $K=F^{\mathrm{nr}}$ and $L=l^{\mathrm{nr}}$. Assume $L/K$ is finite
Galois and the normalized order on $L$ restricts on $K^\times$ to $e$
times the normalized order on $K$, with $e>0$. Write $v$ for the geometric
order on $F^{\mathrm{sep}}$ and $w$ for the restriction to $L$ of the
geometric order on $l^{\mathrm{sep}}$.

`MaximalUnramified.geometricDepth_embedding_iff` proves that for any
$K$-embedding $\tau:L\to F^{\mathrm{sep}}$, any $a\in L$ and any real $r$,

$$
r\le v(\tau a) \quad\Longleftrightarrow\quad er\le w(a).
$$

The proof handles $a=0$ directly. For $a\ne 0$, put $n=[L:K]$ and
$b=N_{L/K}(a)$. The lower geometric order is invariant under
$K$-automorphisms since these fix $F$. The identity of the geometric
and normalized orders on upper units, together with
`LiftComparison.order_invariant`, gives invariance of $w$ under
$K$-automorphisms of $L$. Applying
`FieldTheory.addValuation_norm_of_invariant` to $\tau$ and to the
identity embedding gives

$$
nv(\tau a)=\operatorname{ord}_K(b),\qquad
nw(a)=\operatorname{ord}_L(b)=e\operatorname{ord}_K(b).
$$

Both orders are finite. Cancellation of $n$ gives $w(a)=e v(\tau a)$,
and positivity of $e$ gives the claimed equivalence. The calculation
uses only the order relation on the base and does not choose an
identification between the two separable closures.
