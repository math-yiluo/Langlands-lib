# Integral prime-adic Weil frames along paths

Let \(S\) be a scheme, \(A\) an abelian scheme over \(S\) and \(p\) a prime
with every \(p^n\) invertible on \(S\). This module defines two conditions on a
prime-adic Weil frame at a geometric point of \(S\): integrality for a lattice,
and reduction at level \(p^N\) to given torsion sections of \(A\) over \(S\).
It proves that path transport between geometric points preserves both
conditions. On a connected locally Noetherian base it concludes that if one
geometric point carries a frame with these properties, every geometric point
does. The transport of frames is `PrimeWeilHom0Frame.pathEquiv` (module
`PrimeWeilFramePath`).

## Integral images

The proof uses `Tate.PrimeAdic.rationalTransport_mem_integralImage_iff` from
`HarrisAwayFrameTuple`. It concerns a path
\(e\) between geometric points \(s\) and \(t\), given as an isomorphism of
fibre functors, and a vector \(y\) of the rational \(p\)-adic Tate module at
\(s\). It states that the rational transport of \(y\) lies in the image of
the integral Tate module at \(t\) if and only if \(y\) lies in the image of
the integral Tate module at \(s\). One direction lifts an integral preimage
along \(e\) with integral transport `Tate.PrimeAdic.transport`, which is
compatible with rationalization (`toRational_transport`). The other direction
transports an integral preimage back along the inverse path \(e^{-1}\). The hypotheses
are those of rational transport: finite fibres of finite étale covers at
\(s\) and \(t\) (`hs`, `ht`), the torsion statement
`TorsionFiniteEtaleStatement` (`htor`), and invertibility of the \(p^n\).

## Conditions on a frame

Fix, as in `PrimeWeilFramePath`, a quasi-separated base \(S\), the data of the
dual abelian scheme \(A^\vee\) of `dualAbelianSchemeFromEvaluation` with the
pullback and tensor coherence statements, the Picard-zero stability statement
and the finite Weil transition compatibility; a rationalized homomorphism
\(\lambda\colon A\to A^\vee\); a \(\mathbb Q\)-algebra \(B\) with
\(i\colon B\to\operatorname{End}^0(A)\); and a \(B\)-module \(V\) with a
\(\mathbb Q\)-bilinear form \(\psi\). A frame \(\xi\) at a geometric point
\(s\) is a `PrimeWeilHom0Frame`, an isomorphism
\(\mathbb Q_p\otimes_{\mathbb Q}V\to V_pA_s\) of
\(B\otimes_{\mathbb Q}\mathbb Q_p\)-modules matching \(\psi\) with the Weil
pairing along \(\lambda\) up to a scalar.

- `PrimeWeilHom0Frame.IsIntegralFor ξ Lat`, for a \(\mathbb Z\)-submodule
  \(\mathrm{Lat}\subseteq V\), says that for every
  \(x\in\mathbb Q_p\otimes V\), \(\xi(x)\) lies in the image of the integral
  Tate module \(T_pA_s\) if and only if \(x\) lies in the
  \(\mathbb Z_p\)-span of \(1\otimes\mathrm{Lat}\)
  (`Algebra.PadicLattice.padicSpan`). Thus \(\xi\) carries
  \(\mathbb Z_p\otimes\mathrm{Lat}\) onto the image of \(T_pA_s\).
- `PrimeWeilHom0Frame.ReducesTo ξ N b w` takes vectors
  \(b\colon\kappa\to V\) and torsion sections
  \(w\colon\kappa\to A[p^N](S)\) over the base. It says that for each
  \(k\in\kappa\) some \(z\in T_pA_s\) has rationalization \(\xi(1\otimes b_k)\)
  and level-\(p^N\) coordinate equal to the value of \(w_k\) at \(s\)
  (`GroupScheme.Tate.levelRestrict` along \(s\)).

`PrimeWeilHom0Frame.isIntegralFor_pathEquiv_iff` proves that the frame
transported along a path \(\delta\) from \(s\) to \(t\) is integral for
\(\mathrm{Lat}\) if and only if \(\xi\) is. Since the transported frame is
\(\xi\) followed by rational transport (`PrimeWeilHom0Frame.pathEquiv_apply`),
this is `rationalTransport_mem_integralImage_iff` at each \(x\).

`PrimeWeilHom0Frame.reducesTo_pathEquiv` proves that if \(\xi\) reduces to
\(w\) at \(b\), so does its transport. The witness at \(t\) is the integral
transport of the witness \(z\) at \(s\). Its level-\(p^N\) coordinate is the
finite-level transport `Tate.levelTransport` of that of \(z\), by definition
of integral transport. The Library's
`HarrisPolarizedWeilLevel.levelTransport_levelRestrict_global` shows that
finite-level transport carries the value at \(s\) of a global torsion section
to its value at \(t\). Both statements assume that each \(\mu_{p^n}\) is
finite étale over \(S\) (instance arguments `hμfin`, `hμet`), as
`pathEquiv` does.

## Geometric points of a connected base

A geometric point here is a `HarrisGeometricPoint S`: an algebraically closed
field \(\Omega\) with a morphism \(\operatorname{Spec}\Omega\to S\).

- `HasIntegralPrimeFrame … Lat a` says that some frame at \(a\) is integral
  for \(\mathrm{Lat}\).
- `HasIntegralPrimeFrameReducingTo … Lat N b w a` says that some frame at
  \(a\) is integral for \(\mathrm{Lat}\) and reduces to \(w\) at \(b\).

`hasIntegralPrimeFrame_of_connected` and
`hasIntegralPrimeFrameReducingTo_of_connected` assume that \(S\) is
connected and locally Noetherian, in addition to the hypotheses above. Each
proves that if the condition holds at one geometric point \(a\), it holds at
every geometric point \(c\). The Library's `geometricPathExists` gives a path
from \(a\) to \(c\), using the finite fibres `HarrisGeometricPoint.finiteFibers`.
The frame at \(a\) is transported along it and the two preservation theorems
apply. The torsion input is the Library's theorem `torsionFiniteEtale`, and
the finite étale instances for \(\mu_{p^n}\) come from `GroupScheme.muFiniteEtale`,
because \(p^n\) is invertible on \(S\).

## References

- R. E. Kottwitz, *Points on Some Shimura Varieties over Finite Fields*,
  J. Amer. Math. Soc. **5** (1992), §5, printed pp. 390–391. In the moduli
  problem there, the abelian scheme carries a polarization compatible with
  the order and level structures defined by fundamental-group-invariant
  orbits of away-adelic similitude frames. This module isolates one prime
  \(p\) invertible on the base and shows that a single integral frame at
  \(p\), optionally reducing to prescribed global torsion sections, exists at
  every geometric point of a connected base as soon as it exists at one.
- B. Edixhoven, G. van der Geer and B. Moonen, *Abelian Varieties*,
  preliminary draft (2012), Chapter X §3, (10.25)–(10.30), printed
  pp. 150–152, registered as
  `edixhoven-vandergeer-moonen-abelian-varieties-draft`: fibre functors at
  geometric points of a connected base and paths between them.
