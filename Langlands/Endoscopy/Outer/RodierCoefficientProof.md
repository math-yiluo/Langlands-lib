# The twisted regular coefficient from the compact projection

`Langlands.Endoscopy.Outer.rodierCoefficient` proves
`RodierCoefficientStatement`. The proof uses the stabilization, descent
and local expansion hypotheses of that statement. Write $\rho$ for the
chosen admissible model of $\pi$, and let $A$ be pullback by
$\rho(\epsilon)$ on the space of $(U,\chi)$-Whittaker functionals.

## The compact projection

Fix $n$ and write $K=K_n$, $\eta=\eta_n$, $m=\operatorname{vol}(K)$,
$e=e_n$ and $W=R.\mathrm{space}(\rho,n)$. Put $P=\rho(e)$.
On $K$, the formula $e(x)=m^{-1}\eta(x)^{-1}$ gives
$e(k^{-1}x)=\eta(k)e(x)$ for $k\in K$. Off $K$ both sides vanish.
Equivariance of the integrated action under left translation now gives
$\rho(k)Pv=\eta(k)Pv$, so the image of $P$ lies in $W$.

For $v\in W$, the integrand $e(x)\rho(x)v$ is the indicator of $K$
with constant value $m^{-1}v$. In `projector_fixes`, the single set
$K$ gives a finite indicator presentation of this algebraic integral.
The set is measurable, compactness makes its measure finite, and openness
and nonemptiness make the measure positive. Hence $Pv=m(m^{-1}v)=v$.
It follows that $W$ is the image of $P$, which is finite dimensional
by admissibility.

## The trace and its transpose

For each $k\in K$, stability supplies $j\in K$ with
$\epsilon k=j\epsilon$ and $\eta(j)=\eta(k)$. Since $\epsilon^2=1$,
also $k\epsilon=\epsilon j$. Applying this identity to a vector in $W$
shows that $\rho(\epsilon)$ preserves $W$. The twisted operator is
$\rho(\epsilon)P$, so its image lies in $W$ and its restriction $T$
there is $\rho(\epsilon)|_W$. `Character.distribution_eq_subspace`
therefore computes the full character value on the twisted test as
$\operatorname{tr}(T)$.

At any index where restriction $E$ is bijective, it identifies the
Whittaker space with $W^\vee$. For $\ell$ in the Whittaker space and
$v\in W$, commutation of $\epsilon$ and $t_n$ gives
$$
 (EA\ell)(v)
 =\ell(\rho(\epsilon)\rho(t_n)v)
 =\ell(\rho(t_n)Tv)
 =(T^\vee E\ell)(v).
$$
Thus $EAE^{-1}=T^\vee$. In `distribution_twisted`, invariance of trace
under transposition and conjugation gives $\operatorname{tr}(T)
=\operatorname{tr}(A)$. Stabilization supplies this bijectivity
eventually. The argument includes the zero Whittaker space.

## Isolating the coefficient

Let $S$ and $(a_j)$ be the neighborhood and remaining coefficients of
the local expansion. Two-sided Haar invariance gives conjugation
invariance of $\Theta_\pi$ by
`Character.distribution_isConjugationInvariant`. Choose one index
where the trace equality and descent both hold, the Lie test $h_n$
has support in $S$, and its Fourier transform isolates the regular
integral. For $J=D.\mathrm{jacobian}$, descent and the expansion give
$$
 J\operatorname{tr}(A)
 =J\Theta_\pi(D.\mathrm{lift}(h_n))
 =c\cdot 1+\sum_j a_j\cdot 0=c.
$$
Finally, for each fixed test $f$, compatibility puts the support of
$D.\mathrm{shrink}(n,f)$ inside the same $S$ for all sufficiently
large $n$. Applying the expansion to these contractions with the same
$(a_j)$ and substituting the value of $c$ proves `Chart.Expands` for
the singleton family.
