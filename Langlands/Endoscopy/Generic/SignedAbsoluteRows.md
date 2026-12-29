# Absolute factors on regular signed orbital rows

`SignedAbsoluteRowsStatement` constructs a system of weights representing
the transfer sum and tests these weights against the absolute Whittaker
factor at every matched lift in a small chart. The comparison uses the
local phase calculation of [SignedFactorWeights](SignedFactorWeights.md).

Use the setting of [SignedClassWeights](SignedClassWeights.md). Thus
$G=\mathrm{GL}_{n+1}(E)$ carries the signed inverse transpose twist
$\theta$ over a finite extension $E/F$ of a characteristic-zero
nonarchimedean local field with an involution over $F$. The norms are
complete and ultrametric. Use embeddings $\iota$ and $i$ of the fixed
group $H$ and its skew Lie algebra $T$, with conjugation action, an
exponential chart $e$ at zero, a two-sided Haar measure $\nu$ on $H$,
a regular Haar measure $\mu$ on $G$, a unitary additive character and
the nondegenerate signed trace pairing on $T$. Write $d_x$ for the
commutator in Lie coordinates. For the opposite shift $i(z)$, let
$r=\dim\ker d_z$ and $d_0=\dim(T/\ker d_z)$. Use the modular powers
$\delta=|2|_F^{\dim X+\dim Y}$ and $\tau=|2|_F^{\dim Y-\dim X}$ of the
upper and lower moving spaces. Assume `TwistedFibers` with factor $\delta$
on a set containing the chart target and a test $u$ on $G$ of integral one.

There is an arbitrarily small open neighborhood $U$ of zero in the chart
source, and open neighborhoods in every root and pairing chart at zero
and the marked point respectively. Fix normalized twisted transfer data
$D$ whose representatives form a class system for $N$. Take an index
$\gamma$, $t\in F^\times$ and $v\in T$ with $t^2v$ in the chart source
and $i(v)$ of separable characteristic polynomial. Suppose every
representative $y$ at $\gamma$ has $y\theta(y)$ of the same characteristic
polynomial as $\iota(e(t^2v))^2$. Set $c=\epsilon(\omega.\mathrm{character})$
for the supplied local constant data and Whittaker character data.

Use any self-dual row $B$ of centralizer masses one representing once
each the $H$-orbits in the matrix conjugacy class of $i(v)$ intersected
with $i(T)$. There are weights $w_j$ such that, putting $B'$ equal to
$B$ with weights $w_j\Delta_1(b_j)$, the transfer sum at $\gamma$ on
the tensor lift of the regular dilation of degree $d_0$ of $\varphi$
equals

$$c\frac{\sqrt\tau}{\sqrt\delta}|t|_F^{-2r} B'(\varphi)$$

whenever the dilation is supported in $U$. Here $b_j$ are the row points
and $\Delta_1$ is the square root of the absolute determinant of the
commutator modulo its kernel.

Let $x\in H b_j$ satisfy $t^2x\in U$. If $g=\iota(e(t^2x))$ fails
$N(\gamma,g)$, then $w_j=0$. At each lift $p^{-1}y\theta(p)=g$ with
$y$ a representative at $\gamma$, there is a unique positive local
volume coefficient $m$ for `D.centralizerMeasure` relative to the
self-dual measure on $\ker d_x$, in the sense of
[SignedCentralizerMass](SignedCentralizerMass.md).

Take absolute pieces $R$ with source quotient coordinates for the tangent
action modulo the full torus. For any displayed root and pairing terms
in the chosen neighborhoods, the leading arguments are regular. Write
$L$ for the product of the leading root terms and marked inverse pairings.
Then

$$
 D.\mathrm{factor}(\gamma,y)=\tau m\, R.\mathrm{absolute}(\epsilon,\omega)
 R.\mathrm{targetLie}.\mathrm{root}
 \quad\Longleftrightarrow\quad w_j=L.
$$

If the scalar equality holds, the root chart fields are proper and both
pairing charts are liftable, then $\lVert w_j\rVert=1$. The transfer sum
formula itself needs none of these extra hypotheses. The construction of
the endoscopic pieces and verification of the scalar and measure
normalizations for particular data remain separate.
