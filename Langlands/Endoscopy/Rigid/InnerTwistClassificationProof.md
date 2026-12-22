# Proof of the classification of rigid inner twists

This module proves the Library statement
`Langlands.Endoscopy.Rigid.RigidInnerTwistClassificationStatement` from
`Langlands.Endoscopy.Rigid.InnerTwistStatement`, in arbitrary universe `u`:

```lean
theorem Langlands.Endoscopy.Rigid.rigidInnerTwistClassification :
    RigidInnerTwistClassificationStatement.{u}
```

This is the classification in T. Kaletha, *Rigid inner forms of real and p-adic groups*,
Ann. of Math. 184 (2016) (source id `kaletha-rigid-inner-forms-2016`), §5.1 (printed
pp. 590–595). Let `F` have characteristic zero with separable closure `K`, let `G` be
connected reductive over `F`, and let `z : Z → G` be a central monomorphism from a finite
group scheme `Z`. Then two rigid inner twists of `G` realized by `Z` are isomorphic
exactly when their cocycles have the same class in `H¹(u → W, Z → G)`, and every class
is the class of a rigid inner twist whose target is connected reductive. The statement
module is imported unchanged and the proof adds no hypothesis. It uses only the standard
axioms `propext`, `Classical.choice` and `Quot.sound`.

The module imports `Langlands.Endoscopy.Rigid.InnerTwistClassificationIff` and
`Langlands.Endoscopy.Rigid.InnerTwistExistence`.

## Declarations

- `RigidInnerTwist.exists_of_cohomologyClass` (in `Langlands.Endoscopy.Rigid`): under the
  hypotheses of the statement, every `x : SchemeRigidH1 W z` is the class of a rigid inner
  twist `t` with `IsConnectedReductive t.target`. The instances `IsGalois F K` and
  `Algebra.IsAlgebraic F K` come from `IsSepClosure F K` and characteristic zero.
  `exists_rigidInnerTwist_of_class` is applied with `hG.isAffineHom` and the affineness
  of the finite morphism `Z.X.hom`. Connected reductivity of the target is
  `RigidInnerTwist.isConnectedReductive_target`.
- `rigidInnerTwistClassification`: the first conjunct is
  `RigidInnerTwist.isIsomorphic_iff_cohomologyClass_eq`, the second is
  `RigidInnerTwist.exists_of_cohomologyClass`.

## Where the work is done

- `Langlands.Endoscopy.Rigid.InnerTwistClassificationIff`: isomorphic twists have equal
  classes, twists with equal classes are isomorphic, and targets of rigid inner twists of
  connected reductive groups are connected reductive.
- `Langlands.Endoscopy.Rigid.InnerTwistExistence` with
  `Langlands.GroupScheme.Rational.FiniteGaloisProjectiveTwist`: every rigid cocycle is the
  cocycle of a rigid inner twist with affine target. The cocycle is descended to a finite
  Galois subextension as a cochain whose defect is central, without using the adjoint
  group.
