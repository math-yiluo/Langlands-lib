# Boundary cancellation for exponential tails

Consider an orthonormal family $e_i$ with a splitting of its Gram matrix
into the Gram matrices of $p_i$ and $w_i$. The motivating example is an
orthogonal projection and its complementary projection. Suppose the tails
$w_i$ have positive decay rates $d_i$ and boundary vectors $b_i$ satisfying
\[
  (d_i+d_j)\langle w_i,w_j\rangle=\langle b_i,b_j\rangle.
\]
`HasCauchyTail` records this relation and positivity of the rates. The
relation is suggested by integrating the pairings of the functions
$t\mapsto e^{-d_i t} b_i$ on the positive half-line. Only the Gram
identity is required here.

For real spectral values $s_i$ suppose the thresholds $q_i=s_i+d_i^2$
are bounded above by $R$ and that boundary vectors belonging to distinct
thresholds are orthogonal. For a finite family, denote the synthesis maps
of $e,p,w,b$ by $E,P,W,B$, respectively. Let $D,S,K$ be diagonal with
entries $d_i,s_i,\sqrt{R-q_i}$. With the inner product linear on the right,
expansion of the Gram matrices gives
\[
 R\|Px\|^2+\langle Bx,BDx\rangle
 =\langle Px,PSx\rangle +\|EDx\|^2+\|WDx\|^2+\|PKx\|^2.
\]
Indeed $\langle w_i,w_j\rangle$ vanishes across distinct thresholds by the
Cauchy relation, and so does $\langle p_i,p_j\rangle$ by orthogonality of
$e$. Thus the coefficient $K_iK_j$ in the last term can be replaced by
$R-q_j$. The remaining mixed terms cancel by the Cauchy relation and
$d_j^2\langle e_i,e_j\rangle=d_i d_j\langle e_i,e_j\rangle$.

`HasCauchyTail.energy_le` takes real parts for $Bx=0$ and drops the last
two squares. In particular, if also $Px=0$, then $EDx=0$, hence $x=0$
by orthonormality and positivity of every rate. `injective_on_ker` and
`exists_subspace` give the dimension of $P(\ker B)$ as the size of the
family less the rank of $B$. Each vector in this subspace has a
zero-boundary representation with spectral pairing bounded above by $R$
times its squared norm. This finite-dimensional argument supplies an energy
estimate for comparison with a truncated spectral count. It does not assert
that any particular truncation gives the assumed Gram matrices.
