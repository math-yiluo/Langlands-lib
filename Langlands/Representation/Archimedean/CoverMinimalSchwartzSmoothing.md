# Holomorphic Schwartz smoothing on the finite convolution range

For a finite central cover of a real reductive group with a minimal
parabolic pair, `coverMinimalSchwartzSmoothingTest` takes the Cayley–Hamilton
combination in the Schwartz space defined by a left-invariant Borel
measure \(\mu\) finite on compact sets. The compression uses a left
convolution \(D\) on continuous functions on the lifted maximal compact
subgroup, with a continuous scalar kernel and a finite Borel measure
there. The range of \(D\) is finite-dimensional. The input test is
continuous and compactly supported, and its compact left average belongs
to the Schwartz space. `coverMinimalSchwartzSmoothingPower` gives the
positive convolution powers in the Schwartz space by closure under
convolution. Each power is compactly supported.
The underlying function agrees with `coverMinimalSmoothingTest`, so its
integrated compact action is the identity on the convolution range
where the compressed action is invertible.

The family is continuous in the Schwartz topology and weakly holomorphic
on that open locus. Applying a continuous linear functional gives a finite
linear combination of the holomorphic Cayley–Hamilton coefficients with
constant multipliers. If the compact restriction of a smooth induced
section lies in the convolution range, the integrated translate at every
compact point is absolutely convergent and recovers that restriction.
If \(D\) is idempotent and \(\mu\) is positive on every nonempty open
set, `exists_coverMinimalSchwartzSmoothingBump` chooses a local cutoff
whose integral and \(L^1\) norm are both one in the neighborhood supplied
by the uniform small-support estimate. Its compact left average is
Schwartz, and its compressed action is invertible on the prescribed
compact parameter set.

Bernstein and Krötz use uniform Dirac approximation and the positive-power
Cayley–Hamilton identity in the proof of Lemma 12.6 of *Smooth Fréchet
Globalizations of Harish-Chandra Modules*, §12.1.5, p. 61 of arXiv v3.
The compactly supported measure convolution used for the projection is
the formula immediately after that lemma on p. 62. The finite-cover
construction takes the combination in the mixed-derivative Schwartz space.
