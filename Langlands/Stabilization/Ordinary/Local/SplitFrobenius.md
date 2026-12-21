# Frobenius elements over the completely split places

`Langlands.Stabilization.Ordinary.Local.SplitFrobeniusStatement` gives
the arithmetic conjugacy class assertion at the end of the proof of
Arthur, *A stable trace formula III*, §8, Lemma 8.2, pp. 126–127.
The statement derives a version for any finite Galois extension of
number fields \(E/F\). The application on p. 127 takes \(E/F\) cyclic.

Fix finite sets \(V\) of finite places of \(F\) and \(S\) of finite
places of \(E\). In the application, the infinite places have already
been discarded. Let \(R\) be `splitFrobeniusSet F E V S`. It consists
of the chosen geometric Frobenius elements in the absolute Galois group
of \(E\) at places \(w\notin S\) lying over \(v\notin V\) such that
\(v\) splits completely in \(E\). Here `SplitsCompletelyAt` means
\([E_{w'}:F_v]=1\) for **every** \(w'\mid v\). The independent set
\(S\) permits further exclusions over \(E\), including primes ramified
in an auxiliary finite Galois extension.

The conjugates of \(R\) are dense in the Krull topology. For any
continuous surjection \(\pi\) onto a discrete group \(\Gamma\), each
\(g\in\Gamma\) therefore has a conjugate in \(\pi(R)\). In particular
the Galois group of a finite splitting field over \(E\) has the
representatives required in the second part of `FrobeniusDetectionStatement`.
The convention `globalGeometricFrobenius` uses the inverse of arithmetic
Frobenius on residues. Inversion permutes the conjugacy classes.

The strengthening to density follows from
`Langlands.GaloisRepresentation.dense_conjugates_globalGeometricFrobenius_degreeOne`.
Exclude ramification and all places above \(V\). Prime absolute norm
forces residue degree one over the place below, and Galois conjugacy
propagates the local degree to all the other places over it.
This argument concerns the absolute Galois group. It does not prove
equidistribution for the idèle class group or the inflation assertion
about Weil group cohomology on pp. 120–121 and 127.
