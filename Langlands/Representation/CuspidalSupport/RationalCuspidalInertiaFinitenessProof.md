# Renard VI.3.4, concluding remark: finiteness of cuspidal inertia classes, proof

`Langlands.CuspidalSupport.rationalCuspidalInertiaFiniteness` proves exactly
`Langlands.CuspidalSupport.RationalCuspidalInertiaFinitenessStatement.{uF, uV}`
(module `Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaFinitenessStatement`).
The field universe `uF` and the representation-carrier universe `uV` are
independent universe parameters of the theorem.
[Statement](RationalCuspidalInertiaFinitenessStatement.md)

## What is proved

The theorem has no hypotheses, and its scope is the whole statement. It covers
every nonarchimedean local field `F` of either characteristic, every connected
reductive group scheme `G` over `F`, every maximal split torus `i : T ⟶ G` and
every generic cocharacter `ν`. The point group `G(F)` carries the canonical
topology `rationalPointTopology F G.X`. The statement's premises are all kept:
local compactness, `NonarchimedeanGroup` and the Hausdorff property of `G(F)`,
`StandardCocharacterStatement`, `HasRelativeRootSystem i` and closedness of the
actual standard unipotent point subgroups.

For every open subgroup `K` of `G(F)` that is compact, the theorem proves that
the set of classes `c : RationalIrreducibleInertiaClass G` is finite, where `c`
ranges over the classes having an irreducible smooth complex representation `π`
(carrier in `Type uV`) with

- `π` cuspidal in the sense of `Aubert.General.IsCuspidal`: its normalized
  Jacquet module vanishes along every proper actual standard parabolic;
- `rationalIrreducibleInertiaClass G π hπ = c`;
- `Nontrivial (fixedVectors π.representation K.toSubgroup)`.

`RationalIrreducibleInertiaClass G` is the quotient of the irreducible smooth
objects by actual unramified twisting followed by isomorphism. No finite length,
admissibility, finite dimension, central character or decomposition premise
occurs. The theorem uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## The implemented proof

The Lean proof is one term:

```
rationalCuspidalInertiaFiniteness_of_jointBasis
  rationalNormKernelFixedLevelFiniteness.{uF, uV}
  rationalNormKernelTwistEquivalence.{uF, uV, uV}
  BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence.{uF}
```

The universe instantiations are explicit. The twist equivalence is used with both
representation carriers in `Type uV`, as the reduction requires.

### The reduction

`rationalCuspidalInertiaFiniteness_of_jointBasis` (module
`Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaFinitenessReduction`)
derives `RationalCuspidalInertiaFinitenessStatement.{uF, uV}` from three
propositions: `RationalNormKernelFixedLevelFinitenessStatement.{uF, uV}`,
`RationalNormKernelTwistEquivalenceStatement.{uF, uV, uV}` and
`BruhatTits.SpecialCompact.JointSpecialCompactBasisExistenceStatement.{uF}`.
[Reduction](RationalCuspidalInertiaFinitenessReduction.md)
Its argument, for fixed data and a compact open `K`, is as follows. Write `N`
for the common rational-character norm kernel
`Plancherel.rationalCommonNormKernel G`.

1. **Special-vertex inputs.** `rationalSpecialVertexCompactInputs_of_jointBasis`
   (module `RationalCuspidalInertiaDecompositionReduction`) obtains from the
   joint basis an apartment datum and a special vertex whose special compact
   subgroup has the special compact properties, the simultaneous standard basis
   and a finite Cartan covering.
2. **Compact restriction (VI.2.1, (a) ⇒ (c)).** At that vertex the theorem
   `Aubert.General.rationalCuspidalCompactRestriction` (module
   `Langlands.Representation.Aubert.General.RationalCuspidalCompactRestrictionProof`)
   shows that the restriction to `N` of every cuspidal smooth representation has
   compactly supported coefficients (`HasCompactSmoothDualCoefficients`).
   [Compact restriction](../Aubert/General/RationalCuspidalCompactRestrictionProof.md)
3. **Level transport.** `rationalNormKernelFixedLevel G K` is the inverse image
   of `K` in `N`. It is compact because every compact subgroup of `G(F)` lies in
   `N` (`isCompact_rationalNormKernelFixedLevel`).
4. **Separation of classes.** `rationalIrreducibleInertiaClass_eq_of_normKernel_hom`
   uses the twist equivalence: if there is a nonzero intertwiner between the
   restrictions to `N` of two irreducible representations, the representations
   differ by an unramified twist, so their inertia classes are equal.
5. **Counting.** `CompactCoefficient.finite_classes_of_compactRestriction`
   (module `Langlands.Representation.CompactCoefficient.FixedTypeEmbedding`)
   chooses a representative of each class of the set. Its restriction to `N`
   has compactly supported coefficients by step 2, so it is semisimple, and a
   nonzero `K`-fixed vector gives a compact irreducible constituent with a
   nonzero vector fixed by the pulled-back level. The class of this constituent
   lies in the fixed stratum `CompactCoefficientClass.fixedStratum` of that
   level. If two representatives give isomorphic constituents, their
   restrictions to `N` admit a nonzero intertwiner, so by step 4 the two classes
   are equal. The assignment is therefore injective, and condition (KF) makes
   its target finite.
   [Fixed type embedding](../CompactCoefficient/FixedTypeEmbedding.md)

### Imported theorems

- `Langlands.CuspidalSupport.rationalNormKernelFixedLevelFiniteness` (module
  `Langlands.Representation.CuspidalSupport.RationalNormKernelFixedLevelFinitenessProof`)
  proves `RationalNormKernelFixedLevelFinitenessStatement.{uF, uV}` without
  hypotheses: condition (KF) of IV.1.7 for `N`. For each compact open subgroup of
  `N`, only finitely many isomorphism classes of compact irreducible smooth
  representations of `N` have a nonzero fixed vector.
  [Condition (KF)](RationalNormKernelFixedLevelFinitenessProof.md)
- `Langlands.CuspidalSupport.rationalNormKernelTwistEquivalence` (module
  `Langlands.Representation.CuspidalSupport.RationalNormKernelTwistEquivalenceProof`)
  proves `RationalNormKernelTwistEquivalenceStatement.{u, uV, uW}` without
  hypotheses, at arbitrary independent universes: Renard VI.3.2(iii). For
  irreducible smooth representations, isomorphic restrictions to `N`, an
  unramified twist equivalence and a nonzero restricted intertwiner are
  equivalent.
  [Twist equivalence](RationalNormKernelTwistEquivalenceProof.md)
- `Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence` (module
  `Langlands.BruhatTits.SpecialCompact.JointBasisProof`) proves
  `JointSpecialCompactBasisExistenceStatement.{u}` without hypotheses: Renard
  V.5.1–V.5.2 at one geometric special vertex.
  [Joint basis](../../BruhatTits/SpecialCompact/JointBasisProof.md)

The binders of the target are passed unchanged to the reduction, and through it
to the imported theorems. The theorem's type is the statement itself, not a
restatement.

## Comparison with the source

The source is David Renard, *Représentations des groupes réductifs p-adiques*,
French edition dated 9 July 2026 (source ID
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`). The
remark after the proof of the theorem of VI.3.4 (printed p.146 / PDF p.152)
states: for every compact open subgroup `K` of `G`, the number of inertia
classes of irreducible supercuspidal representations of `G` having nonzero
`K`-fixed vectors is finite. Renard derives it from the proof of condition (KF)
for `⁰G` (the same page) and from VI.3.3, remark 2 (printed p.145 / PDF p.151):
restriction to `⁰G` induces a bijection between inertia classes of irreducible
supercuspidal representations of `G` and `G`-orbits in `Irr(⁰G)_c`.

The Lean proof follows this route with two differences.

- The representations are cuspidal in the proper-standard Jacquet sense, as in
  the statement. The compact restriction theorem (VI.2.1, (a) ⇒ (c)) supplies
  the compactness on `⁰G` that Renard's supercuspidality hypothesis gives.
- The proof does not use the bijection of VI.3.3, remark 2. It needs only
  injectivity: each class is sent to one compact irreducible constituent of its
  restriction having a `K ∩ ⁰G`-fixed vector, and two classes sent to the same
  constituent are equal by VI.3.2(iii). Finiteness of the fixed stratum then
  bounds the number of classes.
