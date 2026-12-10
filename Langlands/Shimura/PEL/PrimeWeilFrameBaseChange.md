# Base change of integral prime-adic Weil frames

Let \(f\colon S'\to S\) be a morphism of schemes, \(A\) an abelian scheme
over \(S\) and \(A'=A\times_S S'\) its base change
(`(AbelianScheme.baseChange f).obj A`). This module shows that prime-adic
Tate base change identifies the prime-adic Weil frames of \(A'\) at a
geometric point \(s\) of \(S'\) with those of \(A\) at the composite point
\(f\circ s\). The identification preserves and reflects the two conditions
of the module `PrimeWeilFrameLift`: integrality for a lattice, and reduction
to torsion sections, where the sections on \(A'\) are the pulled-back ones.
So the lift conditions `HasIntegralPrimeFrame` and
`HasIntegralPrimeFrameReducingTo` hold at a geometric point of \(S'\) for
\(A'\) exactly when they hold at its image in \(S\) for \(A\).

## Integral images

The Library's `Tate.PrimeAdic.integralBaseChange` is the
\(\mathbb Z_p\)-linear isomorphism \(T_pA'_T\cong T_pA_{T}\) for an object
\(T\) over \(S'\), with \(T\) viewed over \(S\) through \(f\) on the right.
It is built from the torsion comparisons `GroupScheme.Tate.levelBaseChange`.
Its scalar extension to \(\mathbb Q_p\) is
`Tate.PrimeAdic.rationalBaseChange`.

`Tate.PrimeAdic.rationalBaseChange_mem_integralImage_iff f A T p y` states
that, for \(y\) in the rational \(p\)-adic Tate module of \(A'\) at \(T\),
the base change of \(y\) lies in the image of the integral Tate module of
\(A\) if and only if \(y\) lies in the image of the integral Tate module of
\(A'\). Both directions use that the integral comparison is an isomorphism
whose scalar extension is the rational one.

## The tensor-algebra action

Let \(B\) be a \(\mathbb Q\)-algebra and \(i\colon B\to\operatorname{End}^0(A)\)
a homomorphism of \(\mathbb Q\)-algebras. On \(A'\) the algebra \(B\) acts
through \(i\) followed by the Library's `rationalBaseChangeEnd f A`, the base
change of rational endomorphisms. In both cases the rational Tate module is a
\(B\otimes_{\mathbb Q}\mathbb Q_p\)-module by `primeTateAlgebraModule`.

- `rationalBaseChange_primeTateAlgebraAction` proves that rational Tate base
  change intertwines the two actions of \(B\otimes\mathbb Q_p\). On a pure
  tensor \(d\otimes c\) this is \(\mathbb Q_p\)-linearity together with the
  Library's `Tate.PrimeAdic.rationalBaseChange_homMap`, which says that base
  change commutes with the maps induced by homomorphisms. The general case
  follows by additivity.
- `primeTateAlgebraBaseChange f A T p i` is rational Tate base change at
  \(T\) as a \(B\otimes\mathbb Q_p\)-linear equivalence.
- `primeTateAlgebraPointBaseChange f A p i s` is the same equivalence at a
  point \(s\colon\operatorname{Spec}\Omega\to S'\) for a field \(\Omega\),
  with target written at the composite point
  \(f\circ s\colon\operatorname{Spec}\Omega\to S\). This is the form in which
  the frames below are compared.

The `_apply` lemmas record that both equivalences are
`Tate.PrimeAdic.rationalBaseChange` on elements.

## Frames

From here on \(S\) and \(S'\) are quasi-separated schemes in universe 0, as in
`PrimeWeilFramePath`. The data are the following.

- `P : Prerequisites` is the Library's bundle of statements about pullback,
  tensor products and Picard-zero bundles. The module uses its pullback and
  tensor coherence fields, Picard-zero stability and Picard-zero universality.
- `W : DualWitness A` and `W' : DualWitness A'` give the dual abelian schemes
  through `dualAbelianSchemeFromEvaluation`.
- `compatibility` is the finite Weil transition compatibility.
- \(p\) is a prime and \(\lambda\colon A\to A^\vee\) is a homomorphism to
  the dual.
- \(B\) and \(i\) are as above, and \(V\) is a \(B\)-module with a
  \(\mathbb Q\)-bilinear form \(\psi\).

On \(A'\) the polarization is the Library's pullback
`W.pullbackMap P f W' lam`. This is the base change of \(\lambda\) followed
by the comparison of the base-changed dual with the dual of \(A'\).

`primeRationalWeilAlongHom0BilinearMap_pullbackMap` states that the prime-adic
Weil form of \(A'\) at \(T\) along this pullback is the Weil form of \(A\)
along \(\lambda\) at \(T\) viewed over \(S\), evaluated on the rational Tate
base changes of the two arguments. It is the theorem
`primeRationalWeilAlongHom0BilinearMap_baseChange_ofHom` of the module
`WeilPrimeBaseChange`.

`PrimeWeilHom0Frame.baseChangeEquiv … s` is an equivalence between the
`PrimeWeilHom0Frame`s of \(A'\) at the point
\(s\colon\operatorname{Spec}\Omega\to S'\) and those of \(A\) at \(f\circ s\).
The frames on the \(A'\) side use the action \(B\to\operatorname{End}^0(A')\)
and the pulled-back polarization. The frames on the \(A\) side use \(i\) and
\(\lambda\). The equivalence is `FormIso.transport` along
`primeTateAlgebraPointBaseChange`, with the identity on the rational Tate twist
of \(\Gamma(\operatorname{Spec}\Omega)\), where both Weil forms take values.
The compatibility of the forms is the previous theorem. The lemma
`PrimeWeilHom0Frame.baseChangeEquiv_apply` says that the image frame sends
\(x\in\mathbb Q_p\otimes V\) to the rational Tate base change of \(\xi(x)\).

- `PrimeWeilHom0Frame.isIntegralFor_baseChangeEquiv_iff` states that the
  image of \(\xi\) is integral for a lattice \(\mathrm{Lat}\subseteq V\)
  (`PrimeWeilHom0Frame.IsIntegralFor`) if and only if \(\xi\) is. At each
  \(x\) this is `rationalBaseChange_mem_integralImage_iff`.
- `PrimeWeilHom0Frame.reducesTo_baseChangeEquiv_iff` takes vectors
  \(b\colon\operatorname{Fin}(2g)\to V\) and a tuple \(w\) of global
  \(p^N\)-torsion sections of \(A\) (`SectionTuple A g (p ^ N)`). It states
  that the image of \(\xi\) reduces to \(w\) at \(b\)
  (`PrimeWeilHom0Frame.ReducesTo`) if and only if \(\xi\) reduces to the
  pulled-back tuple `pullbackTuple f w` at \(b\). The integral witnesses
  correspond under `Tate.PrimeAdic.integralBaseChange`. Their level-\(p^N\)
  coordinates correspond under the injective comparison `levelBaseChange`.
  The Library's `fibreTuple_pullback` says that the value of a pulled-back
  section at \(s\) corresponds under this comparison to the value of the
  original section at \(f\circ s\).

## Geometric points

For a geometric point \(a\) of \(S'\) (a `HarrisGeometricPoint S'`), the
Library's `HarrisGeometricPoint.comp` gives the composite geometric point
`a.comp f` of \(S\).

- `hasIntegralPrimeFrame_baseChange_iff … Lat a` states that `HasIntegralPrimeFrame`
  holds for \(A'\) (with the base-changed action and the pulled-back
  polarization) at \(a\) if and only if it holds for \(A\) at `a.comp f`.
- `hasIntegralPrimeFrameReducingTo_baseChange_iff … Lat N b w a` states the
  same for `HasIntegralPrimeFrameReducingTo`, with `pullbackTuple f w` on the
  \(A'\) side and \(w\) on the \(A\) side.

Both theorems move frames along `PrimeWeilHom0Frame.baseChangeEquiv` and its
inverse and apply the two preceding theorems.

## References

- R. E. Kottwitz, *Points on Some Shimura Varieties over Finite Fields*,
  J. Amer. Math. Soc. **5** (1992), §5, printed pp. 390–391. The moduli
  problem there is a functor on schemes over the local base, so its
  polarizations, endomorphism actions and level structures are pulled back
  along morphisms of base schemes. This module proves the corresponding
  compatibility for one prime \(p\): integral frames at \(p\), and their
  reduction to global torsion sections, correspond under base change at
  geometric points.
