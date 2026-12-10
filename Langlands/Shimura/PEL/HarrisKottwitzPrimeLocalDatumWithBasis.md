# Changing the basis of the order in a prime-local Harris–Kottwitz datum

Kottwitz's integral moduli problem at a prime \(p\) classifies abelian
schemes with an action of a \(\mathbb Z_{(p)}\)-order, a prime-to-\(p\)
polarization and a prime-to-\(p\) level structure, subject to the
determinant condition on the Lie algebra.
[R. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992), §5, pp. 389–391](https://doi.org/10.1090/S0894-0347-1992-1124982-1)
The problem depends on the order, not on a basis of it. The Library's
prime-local datum `HarrisKottwitzPrimeLocalDatum` nevertheless records
a basis of its order, together with a polynomial over
\(\mathcal O_K\otimes\mathbb Z_{(p)}\) that is the reflex determinant of
that basis, because the determinant condition is stated in coordinates.
This module shows that the basis and its polynomial can be replaced
without changing the moduli problem, and identifies the integer order
of the datum when the basis comes from the integral basis of the Harris
order.

The results unwind the definitions of the moduli problem in the
Library. The one substantial input is the basis independence of the
determinant condition, `HarrisKottwitzPrimeLocalDatum.determinantCondition_iff_of_basis`
in `Langlands/Shimura/PEL/HarrisKottwitzPrimeLocalBasisChange.lean`.

## The datum with a new basis

Let `Dat` be a prime-local datum at \(p\), let \(b\) be a basis of
`Dat.order` over \(\mathbb Z_{(p)}\) indexed by `Fin r`, and let \(f\)
be a polynomial over \(\mathcal O_K\otimes\mathbb Z_{(p)}\) whose image
in \(K\) is Kottwitz's reflex determinant
`kottwitzReflexDeterminantBaseChange` of \(b\).

- `HarrisKottwitzPrimeLocalDatum.withBasis Dat b f hf` is `Dat` with
  basis \(b\) and determinant polynomial \(f\). Its order and all other
  fields are those of `Dat`; `withBasis_order` records this for the
  order.
- `determinantCondition_withBasis_iff`: an action of the order on an
  abelian scheme satisfies the determinant condition of the new datum
  if and only if it satisfies that of `Dat`. This is
  `determinantCondition_iff_of_basis`.

## Tuples, isomorphisms and levels

Since the two data have the same order, lattice and polarization data
and the same determinant condition, their tuples correspond.

- `HarrisKottwitzPrimeLocalTuple.toWithBasis` and `ofWithBasis` keep
  every field of a tuple and only transport the determinant condition.
  They are inverse to each other by definition.
- `rationalAction_toWithBasis` and `rationalAction_ofWithBasis`: the
  rational action of `A` is unchanged, by the uniqueness of the
  rational extension (`rationalAction_unique`).
- `PrimeToPIso.toWithBasis` and `PrimeToPIso.ofWithBasis` transport
  isomorphisms in the prime-to-\(p\) isogeny category, which consist of
  the same isogeny and polarization scalar.
- `AwayFrameFor X ρ a` is the type of frames of `AwayFrame` when the
  away Tate module is made an `A`-module through an arbitrary rational
  action \(\rho\). `exists_awayFrameFor_of_eq` transports the existence
  of a frame with a given underlying map along an equality of rational
  actions.
- `AwayLevel.toWithBasis` and `AwayLevel.ofWithBasis` transport prime-to-\(p\)
  level structures: the orbits are the same, and the frames exist by
  `exists_awayFrameFor_of_eq` applied to the equality of rational
  actions.

## Leveled tuples and the class towers

- `WithAwayLevel.withBasisEquiv b f hf U` is the bijection between
  leveled tuples of `Dat` and of the new datum at the tame level \(U\).
  Both composites are the identity by definition.
- `nonempty_iso_withBasisEquiv_iff`: two leveled tuples are isomorphic
  if and only if their images are.
- `withBasisEquiv_translate`: the bijection commutes with translation
  of levels, by definition.
- `withBasisEquiv_pullbackOver`: the bijection commutes with base
  change along a morphism of base schemes. The proof unfolds both sides
  into the same constructor terms with `dsimp`.
- `classesWithBasisEquiv` is the induced bijection of isomorphism
  classes over a connected base (`Quotient.congr`), with
  `classesWithBasisEquiv_mk`, the compatibility with the tame level maps
  `classesWithBasisEquiv_map` and the compatibility with pullback
  between connected bases `classesWithBasisEquiv_pullback`.
- `connectedClassTowerWithBasisIso` is the natural isomorphism of the
  tame level functors `connectedClassTower` over a connected base, and
  `classTowerWithBasisIso` that of the product functors `classTower`
  over a locally Noetherian base, taken componentwise.
- `classTowerPresheafWithBasisIso` is the natural isomorphism
  `classTowerPresheaf Dat P hAway compatibility ≅ classTowerPresheaf (Dat.withBasis b f hf) P hAway compatibility`.
  Its naturality in the base reduces, through the definition of
  `classTowerPullback` on connected components, to
  `classesWithBasisEquiv_pullback`.

## Transfer along an isomorphism of class-tower presheaves

Let \(\Theta\) be a natural isomorphism between the class-tower
presheaves of two prime-local data at \(p\).

- `integralLevelFunctorIsoOf Θ U` is the induced isomorphism of the
  moduli functors `integralLevelFunctor` at the tame level \(U\), and
  `integralLevelFunctorIsoOf_naturality` its naturality in \(U\).
- `IntegralRepresentation.transfer Θ` turns a representation of the
  moduli functor of the first datum into one of the second, with the
  same representing scheme. `levelMap_transfer`: the morphisms of
  representing schemes induced by an arrow of tame levels
  (`IntegralRepresentation.levelMap`) are unchanged.
- `integralRepresentabilityStatement_of_iso`,
  `integralLevelMapFiniteEtaleStatement_of_iso` and
  `integralDivisionProperStatement_of_iso` deduce
  `IntegralRepresentabilityStatement`,
  `IntegralLevelMapFiniteEtaleStatement` and
  `IntegralDivisionProperStatement` for the first datum from the same
  statement for the second. The representing schemes, their structure
  morphisms and the level maps are the same, so smoothness, finiteness,
  étaleness and properness carry over unchanged.
- `integralRepresentabilityStatement_withBasis_iff`,
  `integralLevelMapFiniteEtaleStatement_withBasis_iff` and
  `integralDivisionProperStatement_withBasis_iff`: each of the three
  statements holds for `Dat.withBasis b f hf` if and only if it holds
  for `Dat`. They apply the transfer theorems to
  `classTowerPresheafWithBasisIso` and its inverse.

## The integral basis of the Harris order

Suppose the order of `Dat` is the \(\mathbb Z_{(p)}\)-span of the Harris
order `harrisHodgePELIntegralOrder` (hypothesis `hOrder`). The integral
basis `harrisHodgePELIntegralBasis` of the Harris order then gives the
basis `integralBasisOrderBasis hOrder` of `Dat.order`, from
`Langlands/Shimura/PEL/HarrisKottwitzIntegralGlobalDeterminant.lean`.

- `integralBasisDeterminant_map`: let \(f\) be a polynomial over the
  \(T\)-integers of \(K\) whose image in \(K\) is the reflex determinant
  `integralBasisReflexDeterminant` of the integral basis, and let \(p\)
  not lie below \(T\). Then the image of \(f\) in
  \(\mathcal O_K\otimes\mathbb Z_{(p)}\) (`integerToPrimeLocal`) maps to
  the reflex determinant of `integralBasisOrderBasis hOrder` in \(K\).
  So it is an admissible determinant polynomial for `withBasis`.
- `integerOrder_withBasis_integralBasis`: for the basis
  `integralBasisOrderBasis hOrder` and any admissible polynomial, the
  integer order `HarrisKottwitzPrimeLocalDatum.integerOrder` of the new
  datum is the Harris order. The integer span of \(1\) and the basis is
  the Harris order, because the integral basis spans it and \(1\) lies
  in it. The stabilizer `PEL.latticeStabilizer` of an order is the
  order itself: test against \(1\) in one direction, and use
  multiplicative closure in the other. The Harris order is stable under
  the positive involution (`involution_mem_harrisHodgePELIntegralOrder`),
  so its involution-stable core `PEL.involutionStableCore` is the
  order.
