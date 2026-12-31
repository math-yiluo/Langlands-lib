# The height spectrum of the real epsilon map

`RealEpsilonSpectrumStatement` treats Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, IX.8.3 (2), printed p. 1117, with the
polar equations and strip convention of IX.5.2 (3)–(4), p. 1066.

Fix an elliptic representation of a component of the real Levi. Write
$Y_X(q)=I^{K\tilde M}(\tilde\pi,X,q)$, in the same Haar coordinates on
all three terms. The statement is in terms of the linear family `Y` for
this reading. The height space $E$ has Euclidean coordinates identifying
it with its dual. The spectral space $V$ models the complexified dual,
`re` models real part, and `axis` sends $t$ to the parameter $2\pi i t$.
These coordinate interpretations and the representation giving the
reading are external. The Lean argument uses continuity and additivity of
`re` and the explicit spectral assumptions below. With these conventions
`HeightSpectrum` uses the negative Fourier kernel $e^{-2\pi i\langle t,X\rangle}$
to pass from the axis to heights.

## Meromorphic continuation and decay

`ClearedTubes` asks for a quotient presentation on a tube over an open
neighbourhood of each compact set of real parts. Off the zeros of a
product $P$, one has $F=H/P$ with $H$ holomorphic and rapidly decreasing
in all compact substrips of that tube. Here $P$ is a finite product of
factors $\ell(z)+c$ with nonzero $\ell$ from `roots`, the supplied set of
coroot evaluations $z\mapsto\langle z,\check\alpha\rangle$. Thus the
allowed hyperplanes have the form of IX.5.2 (3), with constant $-c$.
Repetitions allow higher orders. The product depends on the compact set,
so there is no assertion of global finiteness. Values assigned on its zero
set do not enter the quotient identity.

`RegularTubeDecay` requires that on any open tube a holomorphic function
agreeing with $F$ wherever $F$ is analytic has rapid decay on every compact
substrip. This includes regular representatives across cancellations. The
precise estimate is $(1+\|z\|)^N |G(z)|\le C$ for every natural $N$ on each
such substrip, as in `RapidOnTubes`. The formulation tests strips inside
open tubes of holomorphy.

## Inputs and conclusion

* For every full compact class, including ones without finite compact
  types, assume the compact spectral assertion used on p. 1117. Its
  spectrum is Schwartz on the axis and entire with rapid decay in strips.
* For the two compact theta terms `D.c` and `D.c'` at the bottom Levi,
  assume `ClearedSpectrum` for the given input classes, intended to be
  finite under the compact group. This includes a Schwartz axis spectrum,
  analyticity there, and `ClearedTubes`. These are explicit strengthened
  inputs for the uses of IX.5.11, p. 1082, and IX.6.6, p. 1095. In
  particular the estimates after clearing denominators and finiteness over
  compact sets of real parts are assumed separately from the decay on
  pole-free strips in the text.

Given `VerticalDivisionStatement` and existence of compact corrections,
there is a Schwartz function $\psi(X)=Y_X(\epsilon^K_{\tilde M}(f))$.
Its positive Fourier transform on the axis extends to $F$ analytic there,
with `ClearedTubes` and `RegularTubeDecay`. The map is the one defined in
`RealEpsilon` by subtracting the theta difference from a compact correction.
