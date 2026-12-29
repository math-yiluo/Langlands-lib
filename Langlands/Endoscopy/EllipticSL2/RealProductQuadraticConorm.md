# Fixed translates with quadratic orbital decompositions

`QuadraticConorms` is a sufficient hypothesis on **actual** orbital integrals
in the setting of `Stabilization.TwistedElliptic.OrbitalAverage`. The
reduction here combines `RealProductQuadraticExpansion` with
`TransferFactor.ArchCentralFiniteSums`. It is conditional on the stated
decompositions. It does not construct an adelic transfer or assert that any
given endoscopic datum has these decompositions.

## The two decompositions

Fix the global data over a number field \(K\), a source function \(f\), a
target function \(g\), measures \(m\), and a family \(P\) indexed by the
positive twisted centre. Each \(P(l)\) is a finite formal linear combination
of real \(\mathrm{SL}_2\) test tuples paired with finite Schwartz–Bruhat tests.
Use a finite set of real places indexed by \(I\), a radicand \(d\) nonsquare
at those places, a finite coordinate window \(W\), central tuples \(z_j\)
with signed Jordan quotient measures \(A\), and an assignment \(\pi\) of
target indices to central tuples.

For every admissible triple, linked rational conorm and target orbital
datum, `QuadraticConorms` requires coefficients \(b,p,c\) common to **all**
translates \(l\). They can depend on that triple, conorm and orbital datum.

* The source orbital integral of `translate l f` is `sourceExpansion`
  applied linearly to \(P(l)\). Here \(b\) weights regular rational rows
  and \(p_{j,e}\) weights the signed Jordan terms on the finite test.
* The target orbital integral of `shift B D (m.n l) g` is
  `transferredExpansion` applied linearly to the same \(P(l)\). This
  applies ordinary real test transfer at each selected place and evaluates
  `torusExpansion` with the same \(b\) and finite masses \(c_k\).
* At each local row \(v\), the array \(p_{j,e}(v)\) must be `weights`
  with factors `factors μ dt (realLambda ∘ a) t` and central coefficients
  \(\sum_{\pi(k)=j}c_k(v)\). In particular the sign and inverse Jordan
  measure scale appear at each real place.

## Passing to a common interpolable functional

Suppose \(K\) is totally real, \(d\) is nonsquare in \(K\), the nonempty
real index set covers all real places without repetition, \(W\) is open
and the \(z_j\) are distinct. The real group measures \(\mu_i\) are Borel
Haar. The parameters \(u_i\) are nonnorms and `CompatibleOrbits` holds
for \(\mu_i,dt_i,\nu_i\) at every regular point.

`QuadraticConorms.conormSums` accepts any continuous odd torus characters,
a Hecke character of \(K(\sqrt d)\) satisfying `FiniteNormalization` on a
neighbourhood of a finite tuple, any projecting principal sample and target
lifts, and any auxiliary scales. The finite normalization compares the square
of the finite product with the product of the torus characters on all lifts
of regular samples in that neighbourhood. Smoothness, the χ-data condition
and the root parameter identity follow for the inverse polar pullbacks.
The target lifts must project to the indicated \(z_{\pi(k)}\).

For each linked conorm and orbital datum, the proof takes `quadraticExpansion`
with coefficients \(b,p,c\). `quadraticExpansion_iff` and
`finiteOrbitInterpolation_measured_iff` give interpolation. Pulling the
finite combinations back along the two test maps and using
`quadraticExpansion_source` and `quadraticExpansion_target` identifies both
orbital integrals. This yields `ConormSums` with actual classical transfer
on the auxiliary side.

`QuadraticConorms.matchesTranslates` requires each assigned central tuple
to have diagonal sign. `centralLifts_iff` then provides target lifts.
The proof uses `sampleUnit`, the odd characters from `realChi` and
`exists_finiteNormalization`, taking the full window on the empty set of
finite places for the normalization. `quadratic_aligned` gives equality of
regular row sums with relative character one. `ConormSums.matchesTranslates`
now compares the two translates of the original fixed functions for every
central parameter, including at singular conorms.

Finally `QuadraticConorms.averagedMatching` applies `OrbitalAverage.averaged`
with its `Inputs`, connected reductivity, quasi-semisimplicity at the
identity, split regularity, elliptic measures and both test-function
hypotheses. The resulting equality uses the measure ratio of
`AveragedMatching`.
