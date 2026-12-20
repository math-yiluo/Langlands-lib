# Reading the local endoscopic character from a matrix entry

`Langlands.Endoscopy.EllipticSL2.KappaStatement` asks for the relative
weight in T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis
on SL₂*, Example 3.4, (3.5.1), Proposition 3.28 and Example 3.37,
pp. 61, 69–70 and 74–75 (`singapore-endoscopy-beyond-2024`, PDF pp. 74,
82–83 and 87–88, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

Let $F$ be a nonarchimedean local field of characteristic zero with
separable closure $K$, or take $F=\mathbf R$ and $K=\mathbf C$. Write
$E=F(\eta)$ for the quadratic field given by $\eta^2=d$ and $T$ for its
norm-one torus. Take any embedding $E\hookrightarrow K$ to specify the
[dual point](../LocalDuality/QuadraticKappa.md) $s=-1$. For $z=a+b\eta$
of norm one with $b\ne 0$ put $\gamma=M_d(z)$ as in [Matrix](Matrix.md).

`ReadsClassSign` requires a geometric transporter $h\in\mathrm{SL}_2(K)$
with $h\gamma h^{-1}=\delta$ for each $\delta\in\mathrm{SL}_2(F)$ of
trace $2a$. For every such $h$ there must be a unique class $c$ satisfying
all the following conditions. It is represented by the [transporter
cocycle](Transporter.md) $h^{-1}\sigma(h)$ in torus coordinates, the
pairing has a value at $c$, and for every $v\in\mathbf C^\times$ its
value is $v$ exactly when
$$
v=\operatorname{classSign}(z,\delta)
  =\kappa_{E/F}(\delta_{12}/b).
$$
Here $\delta_{12}$ is the upper right entry (`δ.val 0 1`) and the
[entry formula](Local.md) extends the norm character by zero at zero.
`KappaStatement` uses [HasTorusValue](../LocalDuality/QuadraticPairing.md)
in the nonarchimedean case and
[HasRealNormValue](../LocalDuality/RealQuadraticPairing.md) in the real case.

The theorem `kappa_of_local_comparisons` proves this implication with five
explicit premises. `ConjugacyStatement` supplies $h$ and a rational
$g\in\mathrm{GL}_2(F)$ conjugating $\gamma$ to $\delta$.
`TransporterStatement` identifies the class of every $h$ with the norm
boundary of $\det(g)$, and `LocalStatement` identifies the norm sign of
$\det(g)$ with the entry formula. `QuadraticPairingStatement` and
`RealQuadraticPairingStatement` supply the character on $H^1(F,T)$ and
its pairing graph in the respective cases. Applying the graph equivalence
to the transporter class gives existence and the asserted value. The
transporter characterization gives uniqueness.
