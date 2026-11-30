# Groups with a finite-kernel homomorphism to a semiabelian group

`Langlands.AbelianScheme.FiniteKernelSplitSemiabelianStatement` says: over an
algebraically closed field, a smooth connected commutative algebraic group
that maps with finite kernel to an extension of an abelian variety by a split
torus is itself an extension of an abelian variety by a split torus. The
module states the proposition and does not prove it.

## Statement

The universe is `u`. For every field `k` in universe `u` with `IsAlgClosed k`
and all commutative group schemes `G` and `G'` over `Spec k`
(`CommGroupScheme`, from `Langlands/AbelianScheme/GroupScheme.lean`), if

- `G` is smooth (`Smooth G.X.hom`) and quasi-compact (`QuasiCompact G.X.hom`)
  over `k`, so that it is of finite type, and its underlying space is
  connected (`ConnectedSpace G.X.left`);
- `G'` has a split semiabelian presentation
  (`Nonempty (SplitSemiabelianPresentation G')`, from
  `Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`): a
  smooth surjective homomorphism onto an abelian variety whose
  scheme-theoretic kernel is isomorphic to a split torus `𝔾_m^r`;
- `φ : G ⟶ G'` is a homomorphism whose scheme-theoretic kernel
  `CommGroupScheme.kernel φ` is finite over `k`
  (`IsFinite (CommGroupScheme.kernel φ).X.hom`),

then `G` has a split semiabelian presentation. The hypotheses on `G` are
those of `CommutativeChevalleyStatement`.

## The argument

The following argument shows why the statement holds; the module does not
contain it. By Chevalley's theorem for commutative groups
(`CommutativeChevalleyStatement`, proved as `commutativeChevalley` in
`Langlands/AbelianScheme/CommutativeChevalleyProof.lean`), `G` is an
extension of an abelian variety `B` by a smooth connected affine commutative
group `H`. Over the algebraically closed field `k`, `H` is the product of a
torus `T` and a unipotent group `U`. Let `q' : G' → B'` be the quotient map
of the presentation of `G'`, with kernel the split torus `T'`. The composite
`H → G' → B'` is a homomorphism from a connected affine group to an abelian
variety, hence trivial, so `φ(H) ⊆ T'`. A homomorphism from a unipotent
group to a torus is trivial, so `φ(U) = 0` and `U ⊆ ker φ`. The group `U` is
smooth and connected, and `ker φ` is finite, so `U` is trivial. Hence
`H = T` is a torus, split because `k` is algebraically closed, and
`SplitSemiabelianPresentation.ofTorusKernel`
(`Langlands/AbelianScheme/SemistableReductionConstruction.lean`) turns the
quotient map `G → B` into a split semiabelian presentation of `G`.

## Relation to the sources

The statement is a derived one. It is the last step of the argument given
for `StrictHenselianUnipotentInertiaIsogenyFactorStatement` in
`Langlands/AbelianScheme/StrictHenselianUnipotentInertiaIsogenyFactorStatement.md`
(the paragraph "Conclusion"), stated over an arbitrary algebraically closed
field.

- Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §7.3, Lemma 5,
  Proposition 6 and Corollary 7 (printed pp. 180–181): isogenies of smooth
  connected commutative groups and the invariance of semiabelian reduction
  under isogeny. The proof of Corollary 7 uses the companion fact that the
  image of a semiabelian group under an isogeny is semiabelian; the
  statement here is the converse direction, for a homomorphism of finite
  kernel that need not be surjective.
- The same book, §7.4, Proposition 3 and its proof (printed pp. 182–183):
  a homomorphism from the special fibre of a model with semiabelian
  reduction to the identity component of the Néron model is shown to have
  finite kernel; the statement here starts from such a finite kernel.
- Milne, *Algebraic Groups* (2017), Theorem 16.13 (printed p. 328): a
  commutative affine algebraic group over a perfect field is the product of
  its largest unipotent subgroup and its largest subgroup of multiplicative
  type; and Corollary 17.25 (printed p. 359), in the setting of affine
  groups of its Chapter 17: a smooth connected affine group over an
  algebraically closed field without nontrivial smooth connected unipotent
  closed subgroup is a torus (in the Library as
  `NoUnipotentSubgroupTorusStatement`). The affine kernel `H` of the
  argument above meets this hypothesis.

The sources treat semiabelian groups whose torus need not be split; here
the field is algebraically closed, so every torus is split, and the
presentation is the one used by `NeronModel.HasGeometricSemiabelianReduction`.
