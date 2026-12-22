# Leading volumes along a common family

`chartTube f U r` is the image of $B_r(0)\times U$ under a chart $f$.
`IsTubeChart` describes a family of centers $w(p)=f(0,p)$, with the image
of the neighborhood filter at $(0,p)$ equal to the neighborhood filter at
$w(p)$. It asks for a real observation $q$ of the transverse size. For
every $\delta>0$ and all $(x,p)$ sufficiently close to $(0,p_0)$,
$$
  |q(f(x,p))-\|x\||\le\delta\|x\|.
$$

`HasTubeVolume` asks that the mass of the tube be finite for small positive
$r$ and that division by $r^n$ give a limit $a\nu(U)$ in the reals. Tests
are compact sets and open sets with compact closure. This variation of the
ball comparison in `ChartBallVolume` allows the parameter $p$ to range over
a fixed set as $r$ decreases.

`HasTubeVolume.eq` proves equality of positive leading constants for two
charts with the same centers, observation, degree and measures. The
parameter space is locally compact Hausdorff and $\nu$ is regular and
positive on nonempty open sets.

For $c>1$ take $\delta=(c-1)/(c+1)$. Choose a relatively compact open
neighborhood $U$ of $p_0$ where both estimates hold at small transverse
radii. For compact $K\subseteq U$, the centers of $K$ lie in the interior
of the second tube with parameter set $U$ at any fixed positive radius.
The tube lemma puts the first tube on $K$ inside this interior for
sufficiently small radii. Comparing both estimates there improves the
second radius to $cr$ when the first is $r$. Taking limits gives
$a\nu(K)\le b c^n\nu(U)$. Inner approximation of $U$ and passage to
$c\downarrow1$ give $a\le b$. Interchanging the charts gives equality.
