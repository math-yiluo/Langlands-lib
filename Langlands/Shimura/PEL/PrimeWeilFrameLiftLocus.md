# The clopen locus of integral prime-adic Weil frames

Let \(S\) be a locally Noetherian scheme, \(A\) an abelian scheme over \(S\)
and \(p\) a prime with every \(p^n\) invertible on \(S\). This module
constructs an open and closed subset of \(S\) on which the frame conditions
of the module `PrimeWeilFrameLift` hold. These conditions are the existence
of an integral prime-adic Weil frame, possibly reducing to given torsion
sections. The subset is described in two ways. A geometric point lies over it
exactly when it satisfies the condition. A morphism \(f\colon T\to S\) lands
in it exactly when the pulled-back abelian scheme satisfies the condition at
every geometric point of \(T\). Since a morphism factors through the open
subscheme on an open subset exactly when its image lies in that subset, the
second description is the form in which the condition on \(T\)-valued points
is compared with that open subscheme. This module does not state that
factorization itself.

## Loci of conditions that are constant on components

Geometric points are `HarrisGeometricPoint`s: an algebraically closed field
\(\Omega\) with a morphism \(\operatorname{Spec}\Omega\to S\).

- `geometricPointImage a` is the image in \(S\) of the closed point of
  \(\operatorname{Spec}\Omega\). `geometricPointImage_comp` computes it for
  the composite point `a.comp f`. `geometricPointImage_ofResidue` shows that
  the geometric point `HarrisGeometricPoint.ofResidue S x` at the algebraic
  closure of the residue field of \(x\) has image \(x\).
- `exists_geometricPoint_component` states that a geometric point whose image
  lies in the connected component \(c\) is the composite of a geometric
  point of the open component subscheme `componentScheme S c` with its
  inclusion `componentι S c`. The proof lifts the morphism along the open
  immersion `componentι` (`IsOpenImmersion.lift`). This is possible because
  \(\operatorname{Spec}\Omega\) has a single point.

For any predicate `cond` on geometric points of \(S\),
`geometricConditionLocus cond` is the union of the connected components of
\(S\) that contain the image of some geometric point satisfying `cond`. Its
carrier depends only on the connected component of a point. The Library's
`componentOpen` and `mem_componentOpen` show that each connected component of
a locally Noetherian scheme is open, so such a set and its complement are
open. Hence the union is a `Clopens S`.

The next two theorems assume the following of `cond`. For every connected
component \(c\) and geometric points \(a,a'\) of `componentScheme S c`, if
`cond` holds at the composite of \(a\) with the inclusion, then it holds at
the composite of \(a'\).

- `mem_geometricConditionLocus_iff` states that the image of a geometric point
  \(a\) lies in the locus if and only if `cond a`. If the image lies in the
  locus, some geometric point \(a_1\) in the same component satisfies
  `cond`. Both \(a_1\) and \(a\) factor through the component subscheme, and
  the hypothesis carries `cond` from \(a_1\) to \(a\).
- `range_subset_geometricConditionLocus_iff` states that a morphism
  \(f\colon T\to S\) has image in the locus if and only if `cond` holds at
  `a.comp f` for every geometric point \(a\) of \(T\). For the converse,
  every point \(x\) of \(T\) is the image of `ofResidue T x`.

## The frame loci

Fix the data of the module `PrimeWeilFrameBaseChange`:

- `P : Prerequisites` is the Library's bundle of statements about pullback,
  tensor products and Picard-zero bundles.
- `W : DualWitness A` gives the dual abelian scheme \(A^\vee\).
- `compatibility` is the finite Weil transition compatibility.
- \(\lambda\colon A\to A^\vee\) is a homomorphism to the dual.
- \(B\) is a \(\mathbb Q\)-algebra with \(i\colon B\to\operatorname{End}^0(A)\).
- \(V\) is a \(B\)-module with a \(\mathbb Q\)-bilinear form \(\psi\).
- \(\mathrm{Lat}\subseteq V\) is a \(\mathbb Z\)-submodule.

For the reducing variant, also fix \(N\), vectors
\(b\colon\operatorname{Fin}(2g)\to V\) and a tuple \(w\) of global
\(p^N\)-torsion sections of \(A\) (`SectionTuple A g (p ^ N)`).

- `primeFrameLiftLocus … Lat` is `geometricConditionLocus` of
  `HasIntegralPrimeFrame … Lat`, for the polarization \(\lambda\) (as a
  rational homomorphism) and the action \(i\).
- `primeFrameReducingLiftLocus … Lat N b w` is `geometricConditionLocus` of
  `HasIntegralPrimeFrameReducingTo … Lat N b w`.

`hasIntegralPrimeFrame_component_constant` and
`hasIntegralPrimeFrameReducingTo_component_constant` verify the hypothesis on
`cond` for these two conditions. Each assumes that every \(p^n\) is a unit in
\(\Gamma(S,\mathcal O_S)\). Let \(\iota\) be the inclusion of a component
subscheme. It is connected and locally Noetherian (Library instances
`componentSchemeConnected`, `componentSchemeLocallyNoetherian`), hence
quasi-separated (Mathlib's `IsLocallyNoetherian.quasiSeparatedSpace`). Over
it, the base change of \(A\) along \(\iota\) gets the dual witness
`W.pullback P ι` and the pulled-back polarization `W.pullbackMap`. The
base-change theorems `hasIntegralPrimeFrame_baseChange_iff` and
`hasIntegralPrimeFrameReducingTo_baseChange_iff` translate the condition for
\(A\) at `a.comp ι` into the condition for the base-changed abelian scheme at
\(a\). For the reducing variant the sections are `pullbackTuple ι w`. The
theorems `hasIntegralPrimeFrame_of_connected` and
`hasIntegralPrimeFrameReducingTo_of_connected` of `PrimeWeilFrameLift` then
pass the condition from \(a\) to \(a'\) on the connected component scheme.
The units \(p^n\) stay units after pullback along \(\iota\).

Consequently:

- `mem_primeFrameLiftLocus_iff` and `mem_primeFrameReducingLiftLocus_iff`
  state that the image of a geometric point \(a\) of \(S\) lies in the
  respective locus if and only if the respective condition holds at \(a\).
- `range_subset_primeFrameLiftLocus_iff` takes a quasi-separated scheme \(T\),
  a morphism \(f\colon T\to S\) and any dual witness \(W'\) for the base change
  \(A_T\). It states that \(f\) has image in `primeFrameLiftLocus` if and only
  if, at every geometric point of \(T\), \(A_T\) has an integral frame. This
  frame is for the polarization `W.pullbackMap P f W' lam` and the action of
  \(B\) through \(i\) followed by `rationalBaseChangeEnd f A`.
- `range_subset_primeFrameReducingLiftLocus_iff` is the same statement for
  frames reducing to the pulled-back sections `pullbackTuple f w`.

Both range theorems combine `range_subset_geometricConditionLocus_iff` with
the base-change theorems at \(f\).

## References

- R. E. Kottwitz, *Points on Some Shimura Varieties over Finite Fields*,
  J. Amer. Math. Soc. **5** (1992), §5, printed pp. 390–391. The level
  structures of the moduli problem there are defined on a connected base
  through a chosen geometric point, as fundamental-group-invariant orbits of
  frames at that point. This module
  shows that for one prime \(p\) invertible on a locally Noetherian base,
  the existence of an integral frame at \(p\), with or without reduction to
  global torsion sections, holds exactly over an open and closed subset, and
  that a morphism lands in this subset exactly when the condition holds for
  the pulled-back family at every geometric point of its source.
