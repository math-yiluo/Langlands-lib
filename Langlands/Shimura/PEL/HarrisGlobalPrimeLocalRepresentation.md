# The global moduli scheme over a prime-local base

This module proves that, over locally Noetherian schemes over
\(\mathcal O_K\otimes\mathbb Z_{(p)}\), the functor of points of the global
moduli scheme of `Langlands/Shimura/PEL/HarrisGlobalModuliScheme.lean` is
isomorphic to the integral Harris moduli functor (`integralLevelFunctor`, in
`Langlands/Shimura/PEL/HarrisKottwitzIntegralRepresentability.lean`) of a
prime-local datum at a principal tame level. This is the comparison, at a prime
\(p\) of good reduction, of a moduli problem over the \(T_0\)-integers of \(K\)
with Kottwitz's moduli problem at \(p\) [Kottwitz, *Points on some Shimura
varieties over finite fields*, J. Amer. Math. Soc. 5 (1992), §5]. The proof
follows the proof of the principal-level representability of the integral
moduli functor in
`Langlands/Shimura/PEL/HarrisKottwitzIntegralPrincipalRepresentability.lean`,
with the principal locus over the prime-local fine moduli scheme replaced by
the global moduli scheme over the \(T_0\)-integral fine moduli scheme.

## Naturality of the points of the global moduli scheme

- `Langlands.AbelianScheme.relativeEndRestrict_comp_apply`: restriction of a
  relative endomorphism of an abelian scheme along a composite of morphisms of
  test objects is the composite of the restrictions. This is functoriality of
  `relativeEndRingFunctor`.

Namespace `Langlands.Shimura.CentralSimpleUnitaryData.GlobalModuli`, with the
data of the global moduli scheme `GlobalModuli.scheme D C f P ℓ₀ k M hd
compatibility Lat T' b` over an affine-base fine moduli scheme `M` of polarized
data of level \(\ell_0^k\) over the \(T_0\)-integers.

- `universal_pullbackCompIso_intertwines`: for a test object `Tm` over
  `M.scheme` and a morphism `c` into it, the polarized comparison
  `M.universal.pullbackCompIso Tm.hom c` between the direct and the successive
  pullbacks of the universal datum carries the relative restriction of an
  endomorphism `v` of `M.universal.pullback Tm.hom` along `c` to the ordinary
  pullback of `v` along `c`. The comparison is the relative base-change
  comparison (`relativeBaseChangeComparisonIso_hom_eq_pullbackCompIso`), which
  intertwines the two (`relativeEndRestrict_comparison_intertwines`).
- `fiberEquiv_comp`: for locally Noetherian test schemes \(T_1\to T\) over the
  \(T_0\)-integers, a map \(x\) from \(T\) to the fine moduli scheme and a lift
  \(\psi\) of \(x\) to the global moduli scheme, the action of the Harris order
  that `fiberEquiv` attaches to the composite lift \(\psi\circ\beta\) of
  \(x\circ\beta\) is the relative restriction along \(\beta\) of the action
  attached to \(\psi\). The lift of the composite to the compatible action
  scheme is the composite of the lifts, and `fiberEquiv_apply_coe` together
  with `relativeEndRestrict_comp_apply` gives the claim.

## The comparison at a prime not below \(T_0\)

Namespace `Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum`.

### Setting

As in `Langlands/Shimura/PEL/HarrisGlobalPrincipalOrdinary.lean`: `Dat` is a
prime-local datum whose \(\mathbb Z_{(p)}\)-order is the
\(\mathbb Z_{(p)}\)-span of the Harris order \(\mathfrak O\) (`hOrder`), the
prime \(p\) lies below no place of \(T_0\) (`hp`), `f` is a \(T_0\)-integral
polynomial whose image is the reflex determinant polynomial of the integral
basis (`hf`), and \(\mathrm{Dat}'\) is `Dat.withIntegralBasis hOrder hp f hf`,
with the integral Harris lattice as reference lattice
(`withIntegralBasisReferenceLattice`, used as a local instance) and
\(e\) = `integerOrderEquivHarris`, the identification of its integer order with
\(\mathfrak O\). The further data are:

- \(d>0\) prime to \(p\) (`hd`, `hdp`) and a normalized degree index of
  \(\mathrm{Dat}'\) (`hidx`);
- a retained place \(v_0\) (`PrimeToFinitePlace p`) with prime
  \(\ell_0\) = `placePrime p v₀`, and \(N\);
- an affine-base fine moduli scheme `M` over the \(T_0\)-integers of polarized
  data of relative dimension \(g=[E:\mathbb Q]\,n^2\), degree \(d^2\) and
  level \(\ell_0^N\);
- a finite set \(T'\) of primes that are units in the \(T_0\)-integers
  (`hT'u`) and prime to \(p\) (`hT'p`), such that every prime outside \(T'\) is
  an auxiliary frame prime not dividing \(d\) (`hT'`), and \(\ell_0\) a unit in
  the \(T_0\)-integers (`hℓ₀`);
- `b`, the reference basis of the integral Harris lattice (`hb`);
- a tame level `U` whose subgroup is the principal congruence subgroup of
  \(\mathrm{Dat}'\) of level \(\ell_0^N\) (`hU`);
- \(g>0\) (`hg`) and the rigidity bound
  \((\mathrm{cubicProjectiveDimension}(g,d)+1)\cdot 6^g\,d\,g! < \ell_0^N\)
  (`hLarge`).

The global moduli scheme is `GlobalModuli.scheme` for this `M`, the integral
Harris lattice, \(T'\) and \(b\), regarded as a locally Noetherian scheme over
the \(T_0\)-integers. A locally Noetherian scheme \(T\) over
\(\mathcal O_K\otimes\mathbb Z_{(p)}\) is regarded over the \(T_0\)-integers
through `integerToPrimeLocal` (`LocallyNoetherianOver.restrict`).

### Main result

- `globalPrimeLocalLevelFunctorIso`: the functor on locally Noetherian schemes
  \(T\) over \(\mathcal O_K\otimes\mathbb Z_{(p)}\) sending \(T\) to the set of
  morphisms over the \(T_0\)-integers from \(T\) to the global moduli scheme
  (lifted to `Type 1`) is isomorphic to
  `integralLevelFunctor Dat' P hAway compatibility U`.

### Proof

The private declarations of the file carry out the following steps.

1. *The datum of a lift.* For \(T\) over \(\mathcal O_K\otimes\mathbb Z_{(p)}\),
   a map \(x\) from \(T\) to the fine moduli scheme and a lift \(\psi\) of \(x\)
   to the global moduli scheme, `GlobalModuli.fiberEquiv` gives an action
   \(\alpha\) of \(\mathfrak O\) on the pullback \(X_x\) of the universal datum
   satisfying `GlobalModuliCondition`. By
   `exists_hasIntegralFullLevelLift_of_globalModuliCondition`, the action
   \(\alpha\circ e\) of the integer order of \(\mathrm{Dat}'\) satisfies the
   prime-local compatibility conditions and the full level of \(X_x\) has an
   integral lift at every geometric point; this is a principal ordinary datum
   (`PrincipalOrdinaryDatum`, in
   `Langlands/Shimura/PEL/HarrisKottwitzPrimeLocalPrincipalComparison.lean`).
2. *Pullback.* For a morphism \(\beta: T_1\to T\), the datum of the composite
   lift is isomorphic to the pullback along \(\beta\) of the datum of the lift:
   the polarized isomorphism is `M.universal.pullbackCompIso`, and it
   intertwines the actions by `fiberEquiv_comp` and
   `universal_pullbackCompIso_intertwines`.
3. *Points on connected tests.* For connected \(T\), a morphism from \(T\) to
   the global moduli scheme gives the class of the principal Harris datum
   `toHarris hU` of its datum. This is compatible with pullback along
   morphisms of connected tests by step 2, `toHarris_pullbackOver` and
   `Iso.toHarris`.
4. *Injectivity on connected tests.* If two morphisms give the same class,
   `nonempty_iso_of_toHarris` gives an isomorphism of their data. Its polarized
   part shows that the two maps to the fine moduli scheme agree
   (`M.classifies`). An isomorphism of the data of two lifts of the same map
   \(x\) is the identity on the polarized datum
   (`PolarizedIso.eq_refl_of_cubicFieldEmbedding`, using `hg`, `hLarge` and that
   \(\ell_0^N\) is invertible on \(T\)), so the two actions of the integer order
   agree; composing with \(e^{-1}\)
   (`comp_integerOrderEquivHarris_comp_symm`), the two actions of
   \(\mathfrak O\) agree, and the two lifts agree because `fiberEquiv` is
   injective.
5. *Surjectivity on connected tests.* Every principal Harris datum over
   connected \(T\) has an ordinary presentation \(y\)
   (`exists_toHarris_iso`, using `hidx`). The fine moduli scheme gives a map
   \(x\) and a polarized isomorphism \(j\) from \(y\) to \(X_x\). Transporting
   the action of \(y\) along \(j\) (`PrincipalOrdinaryDatum.transport`) gives an
   action \(i\) on \(X_x\) with the prime-local conditions. By
   `globalModuliCondition_of_hasIntegralFullLevelLift` (using `hT'p`),
   \(i\circ e^{-1}\) satisfies `GlobalModuliCondition`, so `fiberEquiv` gives a
   lift \(\psi\) of \(x\). The datum of \(\psi\) has the action \(i\)
   (`comp_integerOrderEquivHarris_symm_comp`), so \(j\) is an isomorphism from
   \(y\) to it, and the class of \(\psi\) is the given one.
6. *Arbitrary tests.* A locally Noetherian \(T\) is the coproduct of its
   connected components (`componentDesc`, `component_hom_ext`), and the
   integral moduli functor at \(T\) is the product of its values on the
   components. Steps 3–5 on each component give a bijection, natural in \(T\)
   by `WithAwayLevel.classTowerPullback_app_eq`; `NatIso.ofComponents`
   assembles the isomorphism.
