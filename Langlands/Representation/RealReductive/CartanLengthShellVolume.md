# Haar growth on length and \(\rho\) shells

`IwasawaCoordinates.cartanLengthShellVolume` proves
`CartanLengthShellVolumeStatement` for a positive restricted root basis
and Haar measure on \({}^0G\).

The proof uses the compact double translate description from
`IwasawaCoordinates.positiveCartanChamber`. To compare its split
coordinate with the Cartan length, it rewrites right multiplication by
a compact element as an adjoint action on the logarithm and a
change of left compact factor. Compact conjugation preserves the
positive involution trace form. On the split subspace the Cartan
length is the square root of half the diagonal of this trace form.
It is positive away from zero and positively homogeneous. Minimizing
it on the unit sphere gives the bound on the coordinate norm.

The intersection of the coordinate box with the chamber and the two
interval conditions is closed and bounded. Its image under compact
double translation is the shell, so the shell is compact. Taking the
floors of the two coordinates gives the covering property. The operator
norm of the linear functional \(\rho\) bounds the possible \(\rho\)
indices by a linear function of the length index.

In the split coordinate box the proof picks one representative of
each occupied unit box. Each representative has \(\rho\leq l+1\)
and gives a translate of a fixed compact tube. The mass estimate
`IwasawaCoordinates.cartanTubeVolume` gives a bound proportional to
\(e^{2(l+1)}\) per tube. The bound on the number of boxes yields the
polynomial \((1+j)^m\).

Harish-Chandra uses the same upper exponential rate for the Cartan
density in *Discrete series for semisimple Lie groups II* (1966),
printed p. 17, in the proof of Lemma 11. The proof here uses a local
tube estimate and a finite cover of each shell.

- `harish-chandra-1966-discrete-series-ii`, SHA-256
  `3ad72529bddbfe96e537bc3f49df6aa3223169c2abbe265d858c32c48545f3d9`,
  §7, Lemma 11, printed pp. 16–17.
