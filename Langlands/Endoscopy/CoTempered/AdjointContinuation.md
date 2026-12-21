# Adjointness by meromorphic continuation

`ReflectionAdjoint.AdjointContinuationStatement` isolates the continuation
step of the adjoint law. The two families may act between different induced
representations of a locally compact nonarchimedean group. They are maps
$R(s)\colon I_P(\sigma_s)\to I_P(\tau_s)$ and $R'(s)$ in the other direction,
on a common inducing vector space with a positive Hermitian form $b$,
conjugate-linear in its first variable. One takes $\sigma_s=\pi_s$ and
$\tau_s=\widetilde w\pi_s$ for the Weyl integral of the maximal reflection.
The argument only uses the intertwining property and the hypotheses below.

Let $K$ be compact open with $G=PK$ and $\nu$ a Haar measure on $G$.
Every section of each family at each parameter must extend to a flat family,
meaning that its restriction to $K$ is independent of the parameter. Use
`cross` from [WeylAdjoint](WeylAdjoint.md) to integrate $b$ on the two
restrictions, including when the inducing actions differ. Write $j(s)=-\bar s$.
On a nonempty open set $A$ assume for all $f\in I_P(\sigma_s)$ and
$g\in I_P(\tau_{j(s)})$ that
$$
   \langle e(s)R(s)f,g\rangle_K=\langle f,R'(j(s))g\rangle_K.
$$
Here the normalization comparison $e$ is meromorphic on a connected open
set $S$ containing $A$ and zero, and analytic at zero. On flat input sections
every scalar coefficient given by evaluation at a group element followed by
an algebraic linear functional must be meromorphic on $S$ for $R$ and on
$j(S)$ for $R'$. Assume also that on some punctured interval of the imaginary
axis **all** these coefficient functions are analytic at each point. This
common interval matters because meromorphy alone allows arbitrary assigned
values on exceptional sets that can depend on the coefficient.

The conclusion is the adjoint premise of `MaximalReflectionStatement` with
these actions. For all sufficiently small nonzero purely imaginary $s$ and all
sections $f,g$ at $s$ the displayed identity holds with $j(s)=s$ and both
integrals are `MaximalReflection.pairing`. This conditional reduction requires
neither the multiplicative identity nor regularity of the two families at zero.
It does not supply the chamber identity or the hypotheses on the coefficients.

The scalar principle behind the statement is to conjugate the identity,
making the forward side meromorphic in $s$. The conjugation on the reverse
side then acts on a meromorphic function evaluated at $-\bar s$. A fixed open
subgroup fixes a given flat family and its images, so integration on $K$ can
be expressed using finitely many scalar coefficients independently of $s$.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, 2013,
  `arthur-2013-endoscopic-classification`, SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`,
  Proposition 2.3.1, p. 83, (2.3.10) and the continuation argument on pp. 87–88.
* Mok, *Endoscopic classification of representations of quasi-split unitary
  groups*, arXiv:1206.0882v5, `mok-1206-0882-v5`, SHA-256
  `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`,
  Proposition 3.3.1(b), p. 54, the adjoint equality of (3.3.8).
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3,
  `agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
  §1.7 p. 24 for the Weyl operator and Theorem 6.5.1 Steps 3–4 pp. 115–117
  for the family and its specialization.
