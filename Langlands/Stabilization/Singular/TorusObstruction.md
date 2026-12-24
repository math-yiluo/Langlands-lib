# The obstruction character in the strongly regular case

`TorusObstructionStatement` compares the obstruction of Kottwitz, *Stable
trace formula: elliptic singular terms* (1986), §§6.2–5, pp. 381–382,
with the torus construction `Elliptic.RegularDatum.HasObstruction`.

For any torus $T$, `IsTorusEvaluation` specifies the torus normalization
of (2.2.1) by (2.1.1), §§2.1–2, pp. 373–374. The cohomology map is induced
by the identity on geometric adelic points. The map on dual points is
pullback along $X_*(T)\to\pi_1(T)$. The values are given by
`Elliptic.HasAdelicTorusValue`, using the arithmetic global fundamental
class. The first assertion gives existence and uniqueness of this evaluation
under the explicit input `Elliptic.GlobalTorusTateNakayamaStatement`.

Use a strongly regular elliptic datum, its derived torus representation,
the component comparison $e$ of §6.5, and the lattice and obstruction
group identifications $R,W$ in torus coordinates. Assume that the first
evaluation on the derived torus has the indicated normalization. The
second assertion identifies the regular character $\chi$ of an adelic
conjugacy class with the semisimple obstruction $\chi\circ W$ on all
representatives of that class. Neither the variation pairing nor a choice
of representative enters the normalization.
