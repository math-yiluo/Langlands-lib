# Realizing conjugacy classes over split places

`Langlands.Stabilization.Ordinary.Local.splitFrobenius` proves
`SplitFrobeniusStatement`. This gives the conjugacy class assertion
in Arthur, *A stable trace formula III*, §8, proof of Lemma 8.2, p. 127.
The argument concerns the absolute Galois group of \(E\) and its finite
quotients only. It neither uses nor proves anything about idèle classes.

## The hypotheses and where they are used

- \(E/F\) is a Galois extension of number fields (`IsGalois F E`; it is
  finite since both are number fields). The Galois hypothesis enters
  through the invariance of ramification indices and residue degrees
  over a place of \(F\)
  (`Ideal.ramificationIdx_eq_of_isGaloisGroup`,
  `Ideal.inertiaDeg_eq_of_isGaloisGroup`): it turns
  \(e(w/v)=f(w/v)=1\) at one place \(w\) into
  \([E_{w'}:F_v]=1\) at every \(w'\mid v\), which is the condition
  `SplitsCompletelyAt`.
- \(V\) and \(S\) are arbitrary finite sets. They are removed by
  enlarging the finite exceptional set of the density theorem over \(E\),
  so they do not affect density.
- For the second part, \(\Gamma\) carries the discrete topology and
  \(\pi\) is a continuous surjective homomorphism. Continuity and
  discreteness make each fiber of \(\pi\) open, and surjectivity makes it
  nonempty. No finiteness of \(\Gamma\) is assumed.
- Residue degree one over \(\mathbb Q\) at \(w\) (prime
  `residueCardinality`) is supplied by the density theorem. It gives
  residue degree one over the place below because \(Nw=(Nv)^{f(w/v)}\)
  (`Ideal.absNorm_pow_inertiaDeg`).

## The argument

First remove the finite set \(S\) upstairs, all places of \(E\) over
\(V\), and all places with ramification index different from one.
Finiteness of the second set follows from finiteness of each
`FinitePlacesAbove E v`. Finiteness of the last set follows from
`finite_setOf_ramificationIdx_ne_one`.

Apply `dense_conjugates_globalGeometricFrobenius_degreeOne` over \(E\)
with this union as exceptional set. For each place \(w\) produced,
write \(v\) for the place below. The lemma `splitBelow` uses
\[
 Nw=(Nv)^{f(w/v)}.
\]
The left side is prime, so \(f(w/v)=1\). The exclusions give
\(e(w/v)=1\). For each \(w'\mid v\), Galois invariance of both indices
and `localDegree_eq` give
\[
 [E_{w'}:F_v]=e(w'/v)f(w'/v)=1.
\]
Thus these Frobenius elements belong to `splitFrobeniusSet F E V S`,
and their conjugates already form a dense set.

Finally `hitsClass` takes the fiber of \(g\) under the continuous
surjection \(\pi\) to the discrete group. This is a nonempty open set.
Choose \(trt^{-1}\) in it with \(r\) one of the prescribed geometric
Frobenius elements. Then \(\pi(t)^{-1}g\pi(t)=\pi(r)\), giving the
required representative without any choice of Frobenius compatible
between different local fields.
