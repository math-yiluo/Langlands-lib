# Rational support of a unipotent induction row

`UnipotentInductionRowStatement` is a criterion for writing induction
from a Levi subgroup as a matrix on measured rational unipotent orbits.
It specializes the ordinary adjoint restriction `LeviInduction.resΓ` from
`OrbitalDomains` to the setting of the change of places in J. Arthur,
*A stable trace formula I. General expansions*, §2, pp. 30–34. The linear
interpolation and the test detecting failure of support are consequences
of the distribution basis formalism.

Take an ambient coefficient case $A$ with levels hyperspecial outside
$V$. Let a finite set $B$ index all tagged rational unipotent classes at
$V$ bijectively, and let $P$ be measured rational lifts realizing that
indexing by their unipotent factors. Write $e_x$ for the basis label of
$P_x$, $r_x$ for its measure ratio and $O_x$ for its integral. There is a
linear choice of test $L(c)$ for any tuple $c\in\mathbb C^B$, satisfying
$O_x(L(c))=c_x$ for every $x$.

Let $I$ be a Levi induction satisfying `SemisimpleSupport`. For a
unipotent index $\mu$ of the Levi, write $D_\mu$ for its invariant
basis distribution. Fix $z\in\mathbb C$, possibly zero. The support
condition is
$$
z\,I.\mathrm{res}\Gamma(e,\mu)=0
\qquad(e\in\Gamma_{\mathrm{unip}}\setminus\Gamma_{\mathrm{ell}}).
$$

* For all tests $f$ and constant terms $g$ of $f$, the identity
  $zD_\mu(g)=\sum_x b_x O_x(f)$ holds exactly when the support condition
  holds and $b_x=z\,I.\mathrm{res}\Gamma(e_x,\mu)/r_x$ for all $x$.
* Support is equivalent to the vanishing of $zD_\mu(g)$ whenever all
  $O_x(f)$ vanish. If support fails, one can choose a single such $f$
  with $zD_\mu(g)=1$ for **every** constant term $g$ of that test.
* For a family of measured Levi lifts $Q_y$ with labels $\mu_y$ and
  ratios $s_y$, the matrix identity
  $\sum_x a_{yx} O_x(f)=O_{Q_y}(g)$ for all $f,g,y$ as above holds
  exactly when each row $I.\mathrm{res}\Gamma(-,\mu_y)$ vanishes on
  the nonelliptic unipotent indices and
  $a_{yx}=s_y I.\mathrm{res}\Gamma(e_x,\mu_y)/r_x$.

Semisimple support confines the induced distribution to the identity
part. The finer support condition within that part remains a criterion
to check in applications.
