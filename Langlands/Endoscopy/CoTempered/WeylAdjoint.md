# Adjointness of the absolutely convergent Weyl integrals

`Langlands.Endoscopy.CoTempered.ReflectionAdjoint.WeylAdjointStatement` is the
integral step of Arthur's adjoint argument, written for one maximal reflection.
It is a conditional statement about two actual intertwining maps. Their integral
formulas, including scalar absolute convergence against smooth dual vectors,
are hypotheses. There is no assumption of an inverse law for the maps.

## Pairings and representatives

Let $D=(P,M,N)$ be a `Parabolic` in a second countable locally compact
nonarchimedean group $G$, with $P$ closed and continuous Levi projection.
Write $w$ for the representative of a `Lift D D`. It normalizes $M$. Given two
smooth actions $\sigma,\tau$ on the same complex space $V$ and a positive
Hermitian form $b$ conjugate-linear in its first entry, assume
$$b(\sigma(m)v,\tau(m)v')=b(v,v').$$
For $\pi_s=\exp(sa)\pi_0$ with $a$ real and $\pi_0$ unitary the two actions
are $\pi_s$ and $\pi_{-\bar s}$. `cross` integrates $b$ on the restrictions of
two induced sections to $K$ against a Haar measure $\nu$ of $G$. At equal
actions this is definitionally `MaximalReflection.pairing`.

The forward operator, specified by `Lift.Realizes`, integrates
$f(w^{-1}nx)$ over $(wNw^{-1}\cap N)\backslash N$. `ReverseIntegral`
integrates $g(wnx)$ over $(w^{-1}Nw\cap N)\backslash N$ on the representation
$w\tau(m)=\tau(w^{-1}mw)$, returning a section for $\tau$. This uses the
inverse in the group, even when a chosen lift of the inverse Weyl element
differs by a central element. One can take $w=\mathrm{ls}\cdot\epsilon$ in the
full even orthogonal case. No connectedness or condition $w\in K$ enters.
The assertion is
$$\int_K b(Jf(k),g(k))\,d\nu(k)=\int_K b(f(k),J'g(k))\,d\nu(k).$$

## Measure and geometric hypotheses

`Geometry` requires $K$ compact open with $G=PK$, unimodularity of $N$ and
reciprocal half moduli on $m$ and $wmw^{-1}$. It requires conjugation by
$w$ to preserve the supplied s-finite two-sided Levi Haar measure. Both quotient
measures are the pushforwards of **one** Haar measure $dn$ on $N$ by the
respective quotient maps. In the maximal opposite case both intersections
are trivial. In the coordinates of [RadicalMeasure](RadicalMeasure.md) one
can take $dn$ to be `RadicalChart.volume` and the forward measure to be
`Reflection.maximalMeasure` of that volume. No mass of $K$ or of $K\cap N$
is prescribed. Identifying the actual Chevalley forms of the two quotients
with this common normalization is separate from the implication.

The change of variables is suggested by the left $M$-invariant function
$\Theta(x)=b(f(x),g(wx))$. The two integrals become integrals over $K\times N$
of $\Theta(w^{-1}nk)$ and $\Theta(nk)$. The decomposition $G=PK$ compares
them by left translation after insertion of a function of Levi orbit mass one.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, 2013,
  `arthur-2013-endoscopic-classification`, SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`,
  pp. 82–83 (2.3.7)–(2.3.10), pp. 87–88 (adjunction and (2.3.17)), p. 95 (2.3.26).
  The integral step here combines the same-Levi operator and left translation.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3,
  `agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
  §1.7 pp. 23–24 for the representative and quotient, Theorem 6.5.1
  Steps 3–4 pp. 115–117 for the maximal specialization.
