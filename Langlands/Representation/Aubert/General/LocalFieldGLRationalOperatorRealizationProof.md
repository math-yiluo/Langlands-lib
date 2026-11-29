# Rational-point realization of the GL Aubert operator: proof

`Langlands.Aubert.General.RationalPointFamily.GL.localFieldGLRationalOperatorRealization`
proves `LocalFieldGLRationalOperatorRealizationStatement.{u, v}` at independent
universe levels `u` (the field) and `v` (the representations), with no
hypothesis. The statement quantifies over every field `F` with
`LocalFieldData F`, so over nonarchimedean local fields of every
characteristic, over every rank \(n\), including \(n = 0\), and over every
cocharacter \(\nu\) of the diagonal torus whose coordinates are strictly
decreasing. The proof proves three conjuncts: finite length and exactness for the matrix
functors, the same properties for the literal rational-point functors, and
the operator equality \(p \circ D_{\mathrm{matrix}} = D_{\mathrm{points}} \circ p\)
for every pair of preservation witnesses. Here \(p\) is exact Grothendieck
pullback along the continuous rational-point isomorphism
\(e\) = `GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F`.
[Statement and source references](LocalFieldGLRationalOperatorRealizationStatement.md)

## The matrix functors

`localFieldMatrixParabolicPreservation F T n` proves
`LocalFieldMatrixParabolicExactLength.{u, v} T n`. For every block shape \(B\),
it gives finite-length preservation and short-exact preservation for
`T.normalizedParabolicInductionFunctor B` and `T.normalizedJacquetFunctor B`
at carrier universe `max (u + 1) v`. This is the first conjunct, and the
other two are derived from it.
[Matrix preservation proof](LocalFieldMatrixParabolicPreservationProof.md)

## Transport along one functor square

The section `FunctorSquare` works with topological groups \(A, B, C, D\), two
continuous group isomorphisms \(e_A : C \to A\) and \(e_B : D \to B\), functors
\(\Phi\) on representations of \(A\) and \(\Psi\) on representations of
\(C\) (valued in representations of \(B\) and \(D\)), and a natural isomorphism
\(e_B^* \circ \Phi \cong \Psi \circ e_A^*\) of functors. Here
\(e^*\) is `pullbackFunctor e`, and the Lean hypothesis is written in
diagrammatic order as `Φ ⋙ pullbackFunctor eB ≅ pullbackFunctor eA ⋙ Ψ`.

`preservation_of_functorSquare` transfers the properties from \(\Phi\) to
\(\Psi\). For a representation \(X\) of \(C\),
`GroupTransport.pullbackPullbackSymmIso` gives the isomorphism
\(e_A^* (e_A^{-1})^* X \cong X\), which is the identity on the carrier.
Precomposing the square with \((e_A^{-1})^*\) and cancelling this isomorphism
therefore gives \(e_B^* \circ \Phi \circ (e_A^{-1})^* \cong \Psi\). Pullback along either
isomorphism preserves finite length and short exact sequences
(`pullbackFunctor_preservesFiniteLength`,
`pullbackFunctor_preservesShortExact`). The composition lemmas
`PreservesFiniteLength.comp` and `PreservesFiniteLengthShortExact.comp`
give the properties for the triple composite, and `of_iso` carries them
across the isomorphism to \(\Psi\).

`classMap_of_functorSquare` takes preservation witnesses for both functors
and proves
\(p_B \circ \Phi_* = \Psi_* \circ p_A\) on exact finite-length Grothendieck
groups, where \(\Phi_*\) and \(\Psi_*\) are `FiniteLengthGrothendieckGroup.map`
and \(p_A, p_B\) are `FiniteLengthGrothendieckGroup.pullback`. Both sides are
rewritten with `map_comp` as maps induced by the composite functors, and
`map_eq_of_iso` identifies these maps because the composites are isomorphic.

## The alternating sums

`realizeOperator_of_functorSquares` is stated for an arbitrary locally compact
nonarchimedean group \(H\), a finite index type `Root`, and families
\(P, M, U\) of subgroups indexed by its finite subsets. Each member of the
family has a semidirect decomposition `dec J` and a closed radical `hU J`. A bijection
\(\mathrm{idx}\) from the block shapes of rank \(n\) to these subsets satisfies
\((-1)^{|\mathrm{idx}(B)|} = (-1)^{n - \operatorname{length}(B)}\). Its other
inputs are the modulus statement and the matrix properties. For a continuous isomorphism \(e : H \to \mathrm{GL}_n(F)\)
carrying \(P(\mathrm{idx}\,B)\), \(M(\mathrm{idx}\,B)\) and
\(U(\mathrm{idx}\,B)\) memberwise onto `B.parabolic F`, `B.leviSubgroup F`
and `B.unipotentSubgroup F`, it proves two things.

For each \(B\), `localFieldGLFunctors_of_subgroupEquiv` gives the two actual
squares
\[
e^* \circ i_B \cong i_{\mathrm{idx}\,B} \circ e_L^*,\qquad
e_L^* \circ r_B \cong r_{\mathrm{idx}\,B} \circ e^*,
\]
where \(i\) is normalized induction with the positive half-modulus, \(r\) is
normalized Jacquet restriction twisted by the inverse half-modulus, and
\(e_L\) is the continuous Levi isomorphism obtained from \(e\) and
`B.leviEquivContinuous F`. Every root subset has the form \(\mathrm{idx}\,B\),
because \(\mathrm{idx}\) is surjective. Applying `preservation_of_functorSquare`
to the induction square with \((e_A, e_B) = (e_L, e)\) and to the Jacquet
square with \((e_A, e_B) = (e, e_L)\) gives `ParabolicFiniteLength` for every
\(J\). This is the second conjunct.

Now take arbitrary witnesses `hRat'` for the rational-point family and `hMat'`
for the matrix family. `classMap_of_functorSquare` applied to the two squares
gives \(p_G\, i_{B*} = i_{\mathrm{idx}\,B *}\, p_L\) and
\(p_L\, r_{B*} = r_{\mathrm{idx}\,B *}\, p_G\). Composing them gives
\(p_G \circ i_{B*} r_{B*} = \mathrm{alternatingTerm}(\mathrm{idx}\,B) \circ p_G\).
The two operators are the sums
\[
D_{\mathrm{matrix}} = \sum_{B} (-1)^{n - \operatorname{length}(B)}\, i_{B*} r_{B*},
\qquad
D_{\mathrm{points}} = \sum_{J} (-1)^{|J|}\, i_{J*} r_{J*}.
\]
After evaluation at a class \(x\), linearity of \(p_G\) moves it inside the sum, and
`Fintype.sum_equiv idx` reindexes the matrix sum by the root subsets. The sign
hypothesis matches the coefficients term by term. Both operators take the
witnesses only through arguments of propositional type, so the equality holds
for every choice of witnesses.

## Application to the rational points of GL

The theorem introduces the data of the statement and installs the same instances as the
statement: the evaluation topology on the rational points, local compactness,
the nonarchimedean property and the Hausdorff property transported along
\(e\), and the `Fintype` instance `simpleRelativeRootFintype` on the simple
roots of the diagonal torus with respect to \(\nu\). It then applies
`realizeOperator_of_functorSquares` with:

- the families `parabolic iD ν`, `levi iD ν` and `unipotent iD ν`, the
  decompositions `dec` and the closed radicals `hU` of the statement;
- \(\mathrm{idx}\) = `blockRootSubsetEquiv F ν hν`, which uses that \(\nu\) is
  strictly decreasing, with the sign lemma `blockRootSubsetEquiv_sign`;
- the modulus theorem `Parabolic.localFieldGeneralLinearModulusCompatibility`;
- the matrix properties `localFieldMatrixParabolicPreservation F T n`;
- the three subgroup comparisons `parabolic_blockRootSubsetEquiv`,
  `levi_blockRootSubsetEquiv` and `unipotent_blockRootSubsetEquiv`, read
  memberwise. Each states that the standard rational-point subgroup at
  \(\mathrm{idx}\,B\) is the inverse image of the corresponding matrix
  subgroup.

In rank zero, the unique block shape corresponds to the empty root subset,
and both summands have coefficient \(+1\). The same reindexing covers this case.

## Representation dependencies

The proof module imports `LocalFieldGLRationalOperatorRealizationStatement`,
`LocalFieldGLRationalFunctorsProof`, `LocalFieldMatrixParabolicPreservationProof`
and `OperatorTransport`. The representation-theoretic inputs are the following.

- `localFieldGLFunctors_of_subgroupEquiv`: the actual induction and Jacquet
  squares for a matched triple. It combines `B.generalInductionIso`,
  `B.generalJacquetIso` and `GroupTransport.inductionIso`/`jacquetIso`, using
  the modulus statement to identify the general half-modulus with the block
  one. [Proof](LocalFieldGLRationalFunctorsProof.md)
- `Langlands.Parabolic.localFieldGeneralLinearModulusCompatibility`: over
  every `LocalFieldData F`, rank and block shape, the modulus of the radical of
  the block parabolic is `T.leviModulus B` after the Levi projection.
- `localFieldMatrixParabolicPreservation`. In positive rank, finite length of induction comes from
  `Langlands.AllField.Classification.normalizedInductionFiniteLength`, with
  admissibility of irreducible Levi representations from
  `Langlands.AllField.CuspidalSupport.irreducibleLeviAdmissibility`. In rank
  zero it comes from a direct argument for the trivial group. Finite length of Jacquet restriction
  comes from `Langlands.AllField.Parabolic.normalizedJacquetFiniteLength`,
  with admissibility of irreducible representations from
  `Langlands.AllField.CuspidalSupport.cuspidalEmbedding`. Short-exact
  preservation comes from `Langlands.AllField.Parabolic.normalizedInductionExactness`
  and `Langlands.LocalFieldData.normalizedJacquetMap_exact`.
  `normalizedInductionFiniteLength` uses
  `Langlands.AllField.Classification.irreducibleProductFiniteLength`. That
  theorem embeds an induced product of irreducibles in an induction of
  supercuspidals (`irreducibleProductEmbedding`). It bounds the length of the
  latter by `Langlands.AllField.CuspidalSupport.cuspidalInductionLength` and
  regroups the product by `Langlands.AllField.Parabolic.orderedProductRegrouping`.
  The all-field geometric lemma
  `Langlands.AllField.Geometric.padicGeometricLemma` enters through
  `cuspidalInductionLength`.
  [Proof](LocalFieldMatrixParabolicPreservationProof.md)
- The finite-length Grothendieck API: `pullbackFunctor_preservesFiniteLength`,
  `pullbackFunctor_preservesShortExact`, `FiniteLengthGrothendieckGroup.map_comp`,
  `map_eq_of_iso` and `GroupTransport.pullbackPullbackSymmIso`.

## Classification dependencies

A traversal of declaration types and values was run in the Library's Lean
environment at Library commit `9145ab3b1bf1218dfd7a12818f2d16ee12e4776c`. It
expanded each reached constant of the project module roots `Langlands`,
`FontaineWintenberger`, `Nyll`, `StacksCore` and `StacksFrontier` with
`Lean.ConstantInfo.getUsedConstantsAsSet`, and it assigned each constant to
its defining module. Lean and Mathlib constants were not expanded. A
classification module is one whose name has a `Classification` component.

| Traversal root | Project constants | Defining project modules | Constants from classification modules |
| --- | ---: | ---: | ---: |
| `localFieldGLRationalOperatorRealization` (type and proof) | 31,027 | 2,576 | 67, in 13 modules |
| `LocalFieldGLRationalOperatorRealizationStatement` | 25,740 | 2,074 | 2, in 1 module |
| `localFieldMatrixParabolicPreservation` | 5,301 | 522 | 67, in 13 modules |
| `localFieldGLFunctors_of_subgroupEquiv` | 554 | 50 | 0 |
| `Parabolic.localFieldGeneralLinearModulusCompatibility` | 362 | 37 | 0 |

The counts include compiler-generated auxiliary declarations. Of the
31,027 constants reached from the theorem, 19,486 have names that are not
internal details in the sense of `Lean.Name.isInternalDetail`.

The two classification constants reached from the statement are
`Langlands.FiniteLengthAssembly.finiteLength_comp_surjective_iff` and
`Langlands.FiniteLengthAssembly.length_comp_surjective`, in
`Langlands.Representation.Classification.FiniteLengthProof`. They enter
through exact Grothendieck pullback, whose definition uses
`pullbackFunctor_preservesFiniteLength`. Both concern the length of a module
under a surjective change of acting monoid.

The 67 constants reached from the theorem are exactly those reached from
`localFieldMatrixParabolicPreservation`. They are listed by defining module in
its [proof page](LocalFieldMatrixParabolicPreservationProof.md). Among them are the finite-length theorems
`Langlands.AllField.Classification.normalizedInductionFiniteLength`,
`Langlands.AllField.Classification.irreducibleProductFiniteLength` and
`Langlands.AllField.Parabolic.normalizedJacquetFiniteLength`. Others are
the supercuspidal embedding of irreducible products and the definition of
supercuspidality together with its coinvariant characterizations. The rest
are elementary length lemmas, subquotient and irreducibility transport
helpers, injectivity of the external tensor map, and the determinant identity
on block unipotent radicals. Run separately, the traversal gives the
following for the other direct inputs. The functor transport, the modulus
theorem, the indexing and subgroup comparisons, and the Grothendieck lemmas
`map_comp` and `map_eq_of_iso` reach no classification constant.
`pullbackFunctor_preservesFiniteLength` reaches only the two listed above.

The traversal from the theorem reaches
`Langlands.AllField.Geometric.padicGeometricLemma` and not the p-adic
`Langlands.Geometric.padicGeometricLemma`. Repeated with
`Langlands.AllField.CuspidalSupport.cuspidalInductionLength` left
unexpanded, it no longer reaches the all-field geometric lemma. Repeated with
`localFieldMatrixParabolicPreservation` left unexpanded, it reaches only the
two classification constants of the statement.

None of the 67 constants is a classification theorem for irreducible
representations by segments, multisegments or Langlands data. They are
finite-length, embedding and supercuspidality results, together with helper
lemmas, in modules that the Library places under `Classification`.
