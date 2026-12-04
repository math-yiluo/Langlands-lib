# Monomial cyclic transfer from the restricted cyclic lift and local twist condition

`Langlands.Global.henniartMonomialCyclicTransferLocallyUnstableReduction` proves
`HenniartMonomialCyclicTransferLocallyUnstableReductionStatement.{uK, uW, uP}`.
The proof uses the one-place spaced Proposition 4.8 at `.{uK,uP}` and the restricted
cyclic lift at `.{0,0,uP,uP}`. The Weil representations have independent universe `uW`.
[Reduction statement](HenniartMonomialCyclicTransferLocallyUnstableReductionStatement.md)

## Proof

1. If the image of `E` in `L` lies in the image of `D`, the theorem
   `monomialCyclicTransfer_of_forall_mem_range` applies the one-place Proposition
   4.8 to the Mackey children. Their weak inductions supply the cuspidal classes
   for the restriction of the induced reciprocity representation.
   [Contained case](HenniartMonomialCyclicTransferContainedCase.md)
2. Otherwise, the fields `F ⊆ D ⊆ Lg` and the spaced datum for `ξ` define a
   one-place problem `Q`. The solution from Proposition 4.8 is supercuspidal at
   `Ps.v` and conjugate self-dual. This solution and `π` are weak inductions
   of `ξ`. They have the same rank and Euler polynomials at almost all places,
   so `IsoClass.eq_of_sameEulerPolynomials` identifies their classes by cuspidal
   spectral rigidity. Hence `π` is supercuspidal at `Ps.v` and, by conjugate
   self-duality, at its complex conjugate. These are distinct places by
   `Harris.splitPlaceNeConjPlace`.
3. Choose a character `η` with norm kernel `E` by `HeckeCharacter.cyclicNormKernelCharacter`.
   A representative `S` of `π` has unitary central character by
   `hasUnitaryCentralCharacter_of_isWeakAutomorphicInductionOf` because `ξ` is
   unitary by conjugate inversion. The hypothesis gives
   `¬ S.HasTwistStableSupercuspidalComponent η Ps.v`, which excludes
   `S.IsNonsplitTwistStablePair E η Ps.v` by its conjunct at `Ps.v`. A global
   finite-order determinant self-twist would give an equivalence of the local
   twisted and original components in any supercuspidal presentation at
   `Ps.v`. The proof obtains this equivalence from
   `nonempty_localComponent_equiv_of_finiteOrderDeterminantTwist` and identifies
   the local determinant character via
   `finiteLocalDeterminant_eq_finiteComponent_det`. This would give a stable
   supercuspidal component at `Ps.v`, so the global self-twist is excluded as well.
   The restricted lift applied to `S` then gives a cuspidal class `d` over `E`
   whose singleton isobaric datum is unitary and a weak base change of `π`.
4. On the Weil side, `exists_mul_eq_of_not_forall_mem_range` writes each element
   of `W_{L/F}` as a product of elements from the embedded `W_{L/D}` and
   `W_{L/E}`. Thus the Mackey decomposition has one double coset. The restriction
   of the representation induced from `ξ` is equivalent to its unique
   irreducible unitary summand by `directSumConstFinOneEquiv`.
   The theorem `weakInductionAssociation` gives the association over `F`.
   `IsWeaklyAssociatedIsobaric.restrict_of_weakBaseChange` gives the association
   of the restriction with the singleton data of `d`, and the equivalence
   transports it to the summand. The singleton families give the required
   isobaric and representation data over `E`.
   [Relative Weil base change](../../Automorphic/Unramified/RelativeWeilBaseChangeAssociation.md)

## The retained use of Arthur–Clozel III.4.2(a)

The Mackey calculation supplies the predicted Weil representation in the branch
where `E` lies outside `D`. Constructing its associate by applying Proposition 4.8
over `E` would require a spaced exact-stabilizer datum for the inducing character
over `E`, including a unique auxiliary place in its normal closure and exact
stabilizer for the local character. The supplied spaced datum is over `F`.
If `E` lies outside `Lg`, it is linearly disjoint from `Lg` over `F` because
`E/F` is Galois of prime degree. The conjugates of `D·E` over `E` generate
`Lg·E`, so the inducing field `D·E` for the norm pullback of `ξ` has normal
closure of degree `[Lg : F]` over `E`. The induction on the normal-closure
degree gives no smaller problem in this case.

The local condition at `Ps.v` supplies the twist hypotheses of
`RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement`. At the conjugate
place the proof uses supercuspidality from Proposition 4.8. The restricted lift
is the existence step for the cuspidal class over `E`, and comparison at
unramified places gives the associated Weil representation after the lift.

## Sources

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998), Proposition 4.8 and its proof, printed
  pp. 201–203, and condition (4.12), printed p. 204. Registered
  `harris-1998-local-langlands`, SHA-256
  `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory
  of the Trace Formula* (1989), Chapter III, Definition 1.1 on weak base change
  and Theorem 4.2(a) on the lift, printed pp. 199 and 202. Registered
  `arthur-clozel-1989-base-change`, SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
  The application uses the conjugate pair and the local twist hypothesis
  specified in the restricted lift.
