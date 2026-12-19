# Large primes and the numerical conditions on restricted roots

`Langlands.Endoscopy.Weighted.Unramified.rootBounds` proves the three parts of
[`RootBoundsStatement`](RootBounds.md). The last two concern a characteristic
zero nonarchimedean local field $F$ of residue characteristic $p$ satisfying
`ExponentialBound F r d`. Since $e$ is a positive integer,

$$
d+1\le e\max(\psi(r),d)+1<p.
$$

`ExponentialBound.dim_add_one_lt` extracts this consequence, which also
applies at rank zero.

## Prime order and the moving determinant

For a prime $p$, let $g$ be a rational $n\times n$ matrix with $g^p=1$ and
$g\ne1$. In `primeOrderDimension` the minimal polynomial $\mu_g$ divides
$X^p-1=\Phi_p(X)(X-1)$. If $\Phi_p$ failed to divide $\mu_g$, its
irreducibility over $\mathbf Q$ would make it coprime to $\mu_g$. Cancelling
it would give $\mu_g\mid X-1$, forcing $g=1$. Thus $\Phi_p$ divides
$\mu_g$ and hence the characteristic polynomial by
`Matrix.minpoly_dvd_charpoly`. Comparing degrees gives $p-1=\varphi(p)\le n$.

In `movingOrder`, the integral matrix $\theta$ has size $n\le d$ and finite
order $m>0$. If $m=pk$, then $0<k<m$. The matrix $\theta^k$ is nonidentity
and its $p$-th power is one. The entrywise ring map to rational matrices is
injective, so the preceding argument yields $p-1\le n\le d$, contradicting
$d+1<p$. With $p\nmid m$ and $\theta^m=1$, the theorem
[`movingDeterminant`](RegularNormalizationProof.md) gives
$|\det(1-\theta)|_F=1$ whenever $\det(1-\theta)\ne 0$.

## Coordinates and pullback

`restrictedCharacter` uses the additional hypotheses $p>5$ and
$|B|\le d$ on the finite absolute root family in `RestrictedCharacters`.
For each $\alpha\in S$ choose $\beta$ with $r(\beta)=\alpha\ne0$.
`RestrictedCharacters.smallRootCoordinates` groups the given coefficients by
relative direction. With $E_j=\{e\mid\operatorname{orbit}(e)=\mathrm{some}(j)\}$,
put $c_j=\sum_{e\in E_j}\operatorname{coeff}(\beta,e)$. Interchanging two
finite sums gives $\alpha=\sum_j c_j\Delta_j$. Directions restricting to
zero contribute nothing. Thus $c\ne0$, and the triangle inequality gives

$$
|c_j|\le\sum_{e\in E_j}|\operatorname{coeff}(\beta,e)|
\le\sum_{e\in E_j}\operatorname{mark}(\beta,e)\le6.
$$

The rational independence of $\Delta$ is supplied. The mark inequalities,
coordinate lifts and norm descriptions are also hypotheses of the result.

For a target coordinate $j$, take an integral lift $v$ such that $Dv$ has
only coordinate $j$ nonzero. For a real character $z$, the pairing

$$
\sum_i (D^{\mathsf T}z)_i v_i=\sum_k (Dv)_k z_k=(Dv)_j z_j
$$

recovers $z_j$ by division. This proves `RestrictedCharacters.pullReal_injective`.
Casting to real coordinates now shows that the integral pullback of every
$\alpha\in S'$ is nonzero, since $0\notin S'$. This pullback is an orbit
norm or twice that norm. By invariance, `restrictedNorm_eq` identifies the
norm with $n_\beta r(\beta)$ for the minimal period $n_\beta$ of $\beta$.
Hence $r(\beta)\ne0$, so the witness survives removal of zero from the
source image. This is the membership required by `TwistRoots`.

## Unit powers

A permutation of a finite set has positive minimal period at every point.
By `Function.minimalPeriod_le_card`, $0<n_\beta\le |B|\le d<p$. Thus
$p\nmid n_\beta$, completing the period condition in `TwistRoots`.
Since $p$ is prime and $p>5$, it divides neither $2$ nor $n_\beta$, so it
cannot divide $2n_\beta$ even when this exceeds $d$. For both positive
exponents, `valuation_natCast_eq_one` and `residueNormalizedAbsoluteValue_unit`
give the normalized absolute value one required by `UnitPower`.

## Relation to the sources

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), state (Hyp) in I.6.1, p. 157, and assume it in II.4.1,
p. 300. The coefficient bound occurs in II.4.6, p. 306, and the two
exponents in the proof of II.4.7(5), pp. 307–308
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales orbitales*,
15 May 2006, §4.3(3) and §4.4(H1), p. 48, gives the numerical bound and
its consequence for the order of the pinned action
(`waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256
`5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`).
The argument here derives these numerical inputs for the supplied matrices
and root coordinates. It leaves the verification of the root data for a
particular group and the analytic comparison of germs separate.
