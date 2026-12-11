# `ℓ`-adic frames of integral away frames of prime-local Harris tuples

Fix a prime \(p\), a prime-local Harris datum `Dat` at \(p\) with a chosen
reference lattice \(\Lambda\subset A\) (the class `Dat.ReferenceLattice`), and
a prime-local Harris tuple \(X\) over an \(S\)-scheme with a geometric point
\(a\). Write \(\mathbb A^p_f\) for `PrimeToFiniteAdeles p`, \(v\) for a
retained place (`PrimeToFinitePlace p`) and \(\ell=\) `placePrime p v` for
its prime.

An away frame \(\eta\) of \(X\) at \(a\) (`AwayFrame`) is an
\(A\otimes\mathbb A^p_f\)-linear isomorphism
\(\mathbb A^p_f\otimes A\cong V^p(X_a)\) carrying the base change of the
Hodge PEL form to the away Weil pairing of the tuple's polarization, up to an
isomorphism of \(\mathbb A^p_f\) with the rational away Tate twist. It is
integral (`AwayFrame.IsIntegral`, in
`Langlands/Shimura/PEL/HarrisKottwitzPrimeLocalIntegralFrame.lean`) when it
carries the away span of \(\Lambda\) onto the integral away Tate module and
normalizes the twist with the scalar \(1\); it lifts an ordered full level
\(F\) of level \(k\) (`AwayFrame.LiftsFullLevel`) when, in addition, the
reductions modulo \(k\) of the frame values at the reference basis vectors
are the sections of \(F\) at \(a\).

The module `Langlands/Shimura/PEL/HarrisAwayFrameRestriction.lean` restricts
an away Weil frame (`AwayWeilHom0Frame`) to an \(\ell\)-adic Weil frame
(`PrimeWeilHom0Frame ℓ`) at one retained place. This module applies that
restriction to the away frames of a prime-local Harris tuple and shows that
an integral away frame gives, at every retained place, an \(\ell\)-adic frame
integral for \(\Lambda\) (`HasIntegralPrimeFrame`), and that a lift of a full
level of level \(\ell_0^N\) gives an \(\ell_0\)-adic frame that reduces to its
sections (`HasIntegralPrimeFrameReducingTo`), both in the sense of
`Langlands/Shimura/PEL/PrimeWeilFrameLift.lean`.

## The reference lattice and its residue coordinates

In the namespace
`Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum`:

- `referenceRationalBasis`: the \(\mathbb Q\)-basis of \(A\) obtained from
  the integer basis `Module.finBasis ℤ Dat.referenceLattice` of \(\Lambda\)
  (`Module.Basis.extendOfIsLattice`); `referenceRationalBasis_apply` says its
  vectors are those of the integer basis.
- `span_referenceRationalBasis`: the \(\mathbb Z\)-span of this basis is
  \(\Lambda\).
- `referenceAwayBasis_apply`: the \(\mathbb A^p_f\)-basis
  `referenceAwayBasis` of \(\mathbb A^p_f\otimes A\) consists of the vectors
  \(1\otimes b_i\), with \(b_i\) the integer basis of \(\Lambda\).
- `mem_awayReferenceLattice_iff_mem_awayIntegralSource`: the integral away
  span `awayReferenceLattice` of \(\Lambda\) equals the subgroup
  `awayIntegralSource p Λ` of
  `Langlands/Shimura/PEL/HarrisAwayFrameIntegralOrbit.lean`, that is, a tensor
  lies in it exactly when its \(\ell\)-adic coordinate lies in the
  \(\mathbb Z_\ell\)-span of \(\Lambda\) at every retained place. The proof
  compares both sides with the coordinates of the basis, by
  `mem_awayReferenceLattice_iff` and `padicEvalTensor_mem_padicSpan_iff`.
- `orderedAwayReferenceResidueCoordinates_symm_single`: for a level
  \(k\) prime to \(p\) and an index \(i\) of `Fin (2 * g)`, the residue class
  modulo \(k\) with standard residue coordinate vector `Pi.single i 1` (in the
  ordering by `Fin (2 * g)` of `orderedAwayReferenceResidueCoordinates`) is
  the class of the reference basis vector with index
  `(finCongr Dat.referenceLattice_finrank).symm i`.

## `ℓ`-adic frames of away frames

In the namespace
`Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple`,
for an away frame `η` of `X` at `a` and a homomorphism `pol` from the abelian
scheme of `X` to its dual with `hX : X.polarization = homToHomP p pol`:

- `AwayFrame.toWeilFrame η hX`: the same isomorphism viewed as an away Weil
  frame for the rational homomorphism `Rationalization.ofHom pol`; the
  localized polarization of the tuple and `Rationalization.ofHom pol` have the
  same image (`homPToHom0_homToHomP`). `AwayFrame.toWeilFrame_apply` states
  that the underlying map is unchanged.
- `AwayFrame.mem_awayIntegralImage_iff_of_isIntegral`: if `η` is integral,
  then `η y` lies in the integral away Tate module
  (`GroupScheme.Tate.AwayPlace.awayIntegralImage`) exactly when \(y\) lies in
  `awayIntegralSource p Λ`.
- `AwayFrame.primeFrame η hX v`: the \(\ell\)-adic Weil frame at \(v\),
  defined by `primeFrameOfAway` from `AwayFrame.toWeilFrame η hX`, the basis
  `referenceRationalBasis` and the isomorphisms of the \(\ell\)-adic Tate
  twists of the point with \(\mathbb Z_\ell\) given by
  `nonempty_twistTrivialization_of_isAlgClosed`: the field of the geometric
  point is algebraically closed, and the prime of every retained place is
  nonzero in it because the base lies over `PrimeLocalRingOfIntegers K p`
  (`placePrime_ne_zero`).
- `AwayFrame.primeFrame_one_tmul`: this frame sends \(1\otimes x\), for
  \(x\in A\), to the \(\ell\)-adic coordinate `tateEval v` of
  \(\eta(1\otimes x)\). The proof is `tateEval_awayFrame_eq`.
- `AwayFrame.primeFrame_isIntegralFor` and `AwayFrame.hasIntegralPrimeFrame`:
  if `η` is integral, the \(\ell\)-adic frame at every retained place is
  integral for \(\Lambda\) (`PrimeWeilHom0Frame.IsIntegralFor`), by
  `primeFrameOfAway_isIntegralFor` and the previous item.
- `AwayFrame.primeFrame_reducesTo`: let \(v_0\) be a retained place with
  prime \(\ell_0\), \(N\) a natural number and \(F\) an ordered full level of
  level \(\ell_0^N\). If `η` lifts \(F\), then the \(\ell_0\)-adic frame at
  \(v_0\) reduces at level \(\ell_0^N\) (`PrimeWeilHom0Frame.ReducesTo`) to the
  sections of \(F\) at the vectors \(b_{\sigma(i)}\), \(i\in\) `Fin (2 * g)`,
  where \(\sigma\) = `(finCongr Dat.referenceLattice_finrank).symm`. The
  integral lift of the frame value at \(1\otimes b_{\sigma(i)}\) is the
  \(\ell_0\)-adic component (`awayToPrime`) of the integral away Tate vector
  that the integral realization of `η` attaches to the reference basis
  vector; its reduction is the \(i\)-th section by the definition of
  `LiftsFullLevel` and `orderedAwayReferenceResidueCoordinates_symm_single`.
- `AwayFrame.hasIntegralPrimeFrameReducingTo`: under the same hypotheses
  there is an \(\ell_0\)-adic Weil frame at the point that is integral for
  \(\Lambda\) and reduces at level \(\ell_0^N\) to the sections of \(F\) at
  these vectors (`HasIntegralPrimeFrameReducingTo`).

## Axioms

`#print axioms` reports `[propext, Classical.choice, Quot.sound]` for every
declaration of this module.
