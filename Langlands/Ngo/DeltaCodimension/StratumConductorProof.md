# The conductor on a root valuation stratum

`Langlands.Ngo.DeltaCodimension.stratumConductor` proves
[`StratumConductorStatement`](RootPartition.md). This is the fixed-space
formula for the conductor in Ngô Bảo Châu, *Le lemme fondamental pour les
algèbres de Lie*, §5.7, printed p. 102. The source is
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

Let $a$ lie in the stratum with label $(w,m)$ for a primitive rotation
$\xi$ of order $|W|$. By [`stratumDiscriminant`](StratumDiscriminantProof.md)
the discriminant of $a$ is nonzero as a power series.
Apply [`Local.cameralMonodromyOfRegularArc`](../Local/CameralArcProof.md)
at the given lift $x$ to obtain an inertia element $\sigma$ acting by
$\xi$ at level $|W|$. Using this same $\sigma$, the forward implication
of the stratum equivalence in [`rootLabel`](RootLabelProof.md) gives
a lift $y$ with $\pi_y(\sigma)=w$.

Apply `Local.cameralMonodromyOfRegularArc` at $y$. Independence of the
lift identifies the conductor at $x$ with that at $y$, and the rotation
formula computes the latter from the single element $\pi_y(\sigma)$.
In particular $w$ need only be the image of $\sigma$ at $y$. Writing
$V$ for the split toral Lie algebra, we obtain
$$
\dim V-\dim V^{\pi_x(I)}=\dim V-\dim V^w.
$$
The first assertion of [`cartanAction`](CartanActionProof.md), applied with a finite
basis of the character lattice, identifies this last difference with
`RootValuation.conductor` for the Lie action of $w$.
