# Arithmetic pullback of equal local constituent multisets

The module `Langlands.Automorphic.Unramified.FiniteConstituentsArithmeticTransport`
proves that equality of local constituent multisets
(`IsobaricData.localConstituentsAt`) survives arithmetic pullback of isobaric
data along a field isomorphism (`IsobaricData.arithmeticComap`), with the place
pulled back as well. It is an internal helper result, derived from the Library
modules named below, and cites no source of its own. The declarations are in
the namespace `Langlands.Automorphic`.

Throughout, `e : K ≃+* L` is an isomorphism of number fields whose adele
quotients are compact, and `v` is a finite place of `K`. The place of `L`
corresponding to `v` is `finitePlaceEquiv e.symm v`.

## Result

`IsobaricData.localConstituentsAt_eq_arithmeticComap`: let `D`, `D'` be isobaric
data over `L` whose local constituent multisets agree at
`finitePlaceEquiv e.symm v`. Then the local constituent multisets of
`D.arithmeticComap e` and `D'.arithmeticComap e` agree at `v`.

## Proof

The private lemmas of the module prove the corresponding statement for single
cuspidal classes with a fixed rank index `r`, that is, of actual rank `r + 1`
(cuspidal realizations for `GL_(r+1)`).

- `pullbackEquiv` pulls an equivalence of representations of a group `H` back
  along a group homomorphism `G →* H`.
- `exists_irreducible_presentation`: every cuspidal realization has a spectral
  presentation all of whose finite local components are irreducible. This
  combines `cuspidalIrreducibleAdmissibleFiniteSliceExistence` with
  `CuspidalOperatorRealization.exists_presentation_of_finiteSlice`.
- `finiteLocalClass_eq_of_arithmeticTransport`: let `S`, `T` be cuspidal
  realizations over `L` and `S'`, `T'` cuspidal realizations over `K` such that
  `S'`, `T'` are arithmetic transports of `S`, `T` along `e.symm : L ≃+* K`;
  in Lean the hypotheses are `S.IsArithmeticTransport e.symm S'` and
  `T.IsArithmeticTransport e.symm T'`, with the realizations over `L` as sources
  and those over `K` as targets. Each of the four realizations comes with a
  presentation whose local component at the relevant place (`v` over `K`, and
  `finitePlaceEquiv e.symm v` over `L`) is irreducible. If `S` and `T` have the
  same finite local class at
  `finitePlaceEquiv e.symm v`, then `S'` and `T'` have the same finite local
  class at `v`. The isomorphism `a = localEquiv (r + 1) e.symm v` of local
  general linear groups is compatible with the finite adelic inclusions
  (`finiteEquiv_localInclusion`). `nonempty_localComponent_equiv_of_arithmeticTransport`
  (module `Langlands.Automorphic.LocalArithmeticTransport`) then identifies each
  local component over `L`, composed with `a.symm`, with the corresponding local
  component over `K`. By `CuspidalOperatorRealization.finiteLocalClass_isoClass`
  the hypothesis gives an equivalence of the two local components over `L`.
  Pulling it back along `a.symm` and composing with the two transport
  equivalences gives an equivalence over `K`. Since
  `finiteLocalClass_isoClass` applies to any presentation with an irreducible
  component, independent choices of presentations are allowed.
- `finiteLocalClass_comap_congr`: if two cuspidal classes over `L` have the same
  finite local class at `finitePlaceEquiv e.symm v`, then so do their arithmetic
  pullbacks along `e` at `v`. Choose representatives and irreducible
  presentations of them and of their pullbacks. Apply the previous lemma, using
  `isArithmeticTransport_arithmeticComap` and the symmetry of arithmetic
  transport.

For the result, let `f` send a constituent over `L` to its rank index and local
class at `finitePlaceEquiv e.symm v`. Let `g` send it to its rank index and the
local class of its arithmetic pullback at `v`. The previous lemma shows that `g` factors
through `f`. Write `g = t ∘ f` by `Function.factorsThrough_iff`; the target is
nonempty, containing the class of the constant rank-one cuspidal class
`ConstantFunctions.rankOneCuspidalClass K`. The two multisets in the conclusion
are the images of `D` and `D'` under `g`. Each is therefore the image under `t`
of the corresponding multiset in the hypothesis, so the two are equal.
