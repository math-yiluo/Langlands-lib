# Away Weil frames at geometric points from `ℓ`-adic frames at all retained places

Let \(p\) be a natural number and \(X\) an abelian scheme over a
quasi-separated scheme \(S\). The construction takes the named premises
`P : PolarizedFiniteLevel.Prerequisites` (pullback, tensor and Picard
compatibilities), a dual witness \(W\) for \(X\), and the finite Weil
transition premise `compatibility : RelativeFiniteWeilTransitionStatement`;
these are the explicit hypotheses under which the Library defines Weil
pairings on Tate modules. Let \(\mu : X\to X^\vee\) be a homomorphism to
the dual (written `pol` in the Lean source), and
\(t:\operatorname{Spec}\Omega\to S\) a geometric point with \(\Omega\)
algebraically closed. Let \(B\) be a \(\mathbb Q\)-algebra acting on \(X\)
through a \(\mathbb Q\)-algebra map
\(i : B\to\) `Rationalization.End X`, and \(V\) a finite-dimensional
\(B\)-module over \(\mathbb Q\) with a bilinear form \(\psi\). This module turns
\(\ell\)-adic Weil frames at all retained places \(v\) of
`PrimeToFiniteAdeles p` (\(\ell=\) `placePrime p v`) into one away Weil
frame at \(t\). It uses the assembly of
`Langlands/Shimura/PEL/HarrisAwayFrameAssembly.lean` and the similitude
factors of `Langlands/Shimura/PEL/HarrisAwayFrameScale.lean`.

## Lattices and places

- `Langlands.Algebra.PadicLattice.exists_padicSpan_eq`: two full lattices
  \(L, M\) of a rational vector space have the same \(\mathbb Z_\ell\)-span
  in \(\mathbb Q_\ell\otimes V\) for every prime \(\ell\) not dividing some
  positive integer \(d\). Each lattice has a positive multiple inside the
  other (`exists_nsmul_le_of_fg`), and multiplication by an integer prime
  to \(\ell\) is invertible over \(\mathbb Z_\ell\)
  (`padicSpan_le_of_nsmul_le`).
- `isLattice_span_basis`: the \(\mathbb Z\)-span of a finite
  \(\mathbb Q\)-basis is a full lattice.
- `Langlands.Global.PrimeToFiniteAdeleCoordinates.eventually_not_dvd_placePrime`:
  for \(d>0\), almost every retained place lies over a prime not dividing
  \(d\), since \(v\mapsto\) `placePrime p v` is injective.

## The geometric family and frame

In `HarrisKottwitzPrimeLocalTuple.AwayFrameFamily`, the hypotheses of
`geometric P W compatibility t pol B i V ψ p b hΩ frame L integral hψ hψ₀ hint hpol hiso`
are:

- `hΩ`: every prime \(\ell\) below a retained place is nonzero in
  \(\Omega\);
- `frame v`: an \(\ell\)-adic Weil frame for \(\lambda=\mu\) at every
  retained place;
- `L`: a full \(\mathbb Z\)-lattice in \(V\) on which \(\psi\) is
  integral (`hint`);
- `integral`: at almost every place, `frame v` carries the
  \(\mathbb Z_\ell\)-span of \(L\) exactly onto the integral \(\ell\)-adic
  Tate image;
- `hψ`, `hψ₀`: \(\psi\) is nondegenerate and nonzero;
- `hpol`: \(\mu\) is a polarization;
- `hiso`: at almost every place, \(\mu\) is a prime-to-\(\ell\)
  quasi-isogeny.

`geometric` is the `AwayFrameFamily` for a finite basis \(b\) of \(V\),
built by `ofFrames`. Its twist trivializations are the geometric
trivializations `TateTwist.geometricPrimeTwistTrivializationOfNeZero`. The
cofinite hypotheses of `ofFrames` are obtained as follows.

- **Integrality for the basis lattice.** By `exists_padicSpan_eq`, the
  \(\mathbb Z_\ell\)-spans of \(L\) and of the lattice spanned by \(b\)
  agree at almost every place.
- **Self-duality of the reference lattice.** `exists_padicSpan_selfDual`
  gives self-duality of the \(\mathbb Z_\ell\)-span of \(L\) for
  \(\psi_{\mathbb Q_\ell}\) at almost every place. It transfers to the
  basis lattice in the same way.
- **Self-duality of the Tate image.** Wherever \(\mu\) is a
  prime-to-\(\ell\) quasi-isogeny, the third component of
  `geometricPrimeWeilFormOfNeZero_properties` applies. It is the
  self-duality of the integral Tate image for the Weil form read through
  the geometric trivialization.

`geometricAwayFrame … hp hAway …` (for \(p\neq 0\)) is the away Weil frame
`AwayWeilHom0Frame` obtained by `assemble` from `geometric` with the basis
`Module.finBasis ℚ V`. Here `h : RationalProfiniteIntegerAdeleComparison`
is a full comparison between \(\mathbb Q\otimes\widehat{\mathbb Z}\) and
the finite adeles, and
`hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p` is the
prime-to-\(p\) comparison normalized against it: a ring isomorphism from
the prime-to-\(p\) profinite integers onto the integral prime-to-\(p\)
finite adeles and its rational extension
\(\mathbb Q\otimes\widehat{\mathbb Z}^{(p)}\cong\)
`PrimeToFiniteAdeles p`, both compatible with restriction from \(h\).
The `PrimeToFiniteAdeles p`-module structures on the rational Tate module
and on the Tate twist that `AwayWeilHom0Frame` uses are defined through
`hAway`. By
`tateEval_geometricAwayFrame`, its
\(\ell\)-adic coordinate at \(v\) is `frame v` applied to the
\(\ell\)-adic coordinate of the source.

## Origin

In R. Kottwitz, Points on some Shimura varieties over finite fields,
J. Amer. Math. Soc. 5 (1992), §5, pp. 390–391, \(p\) is a rational prime
and a prime-to-\(p\) level structure on an abelian scheme \(A\) over a
connected base \(S\) is a \(K^p\)-orbit of similitudes
\(V\otimes\mathbb A^p_f\to H_1(A_s,\mathbb A^p_f)\) of skew-Hermitian
\(B\)-modules at a geometric point \(s\), fixed by \(\pi_1(S,s)\). This
module constructs a single similitude of that type at a geometric point
from \(\ell\)-adic similitudes at all retained places of
`PrimeToFiniteAdeles p`; when \(p\) is prime, these lie over exactly the
primes \(\ell\neq p\). It involves no orbit or monodromy condition. The
formulation through cofinite integrality and self-duality is that of this
module.
