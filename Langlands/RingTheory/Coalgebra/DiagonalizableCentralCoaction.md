# The coordinate map of a central diagonalizable subgroup is a central coaction

The module `Langlands.RingTheory.Coalgebra.DiagonalizableCentralCoaction` attaches to a
homomorphism \(f : D(M) \to G\) from a diagonalizable group into an affine group scheme the
Hopf algebra map \(r : \mathcal{O}(G) \to R[M]\) on coordinate rings, and proves that \(r\) is
central in the sense of `Langlands.RingTheory.GroupAlgebraComodule.IsCentral` when \(f\) is
central in the sense of group schemes. It is the bridge from group-scheme centrality, such as
the centrality of the centre of a dual group, to the Hopf-algebraic hypothesis `IsCentral r`
under which the central double twist of a Hopf algebra along \(r\) is formed. All declarations
are in the namespace `Langlands.GroupScheme.AffineCoordinates`.

## Conventions

\(R\) is a commutative ring (`R : CommRingCat`), \(M\) an additive commutative group in the
same universe, and \(G\) a group scheme over \(\operatorname{Spec} R\) whose underlying
scheme is affine (`[IsAffine G.X.left]`). The module uses

- the coordinate Hopf algebra `AffineCoordinates.hopfAlgebra G` of \(G\), written
  \(\mathcal{O}(G)\), with the group-scheme isomorphism `AffineCoordinates.hopfSpecIso G` from
  its relative spectrum to \(G\) (`Langlands.GroupScheme.AffineHopfCoordinates`);
- the diagonalizable group \(D(M)\) = `Diagonalizable.groupScheme R M`, the Hopf algebra
  `Diagonalizable.hopfAlgebra R M` on the group algebra \(R[M]\) = `AddMonoidAlgebra R M`, and
  the isomorphism `Diagonalizable.hopfSpecIso R M` from its relative spectrum to \(D(M)\)
  (`Langlands.GroupScheme.Torus.DiagonalizableHopf`);
- the predicate `Langlands.GroupScheme.IsCentral f` for a homomorphism of group schemes: every
  point of the source maps into the centre of the target
  (`Langlands.GroupScheme.Rational.Characters`);
- the predicate `Langlands.RingTheory.GroupAlgebraComodule.IsCentral r` for a bialgebra
  homomorphism \(r : H \to R[M]\) (`Langlands.RingTheory.Coalgebra.GroupAlgebraComodule`).

## The coordinate map

For \(f : D(M) \to G\) (a morphism `(Diagonalizable.groupScheme R M).toGrp ⟶ G`),
`diagonalizablePullback f : hopfAlgebra G ⟶ Diagonalizable.hopfAlgebra R M` is the morphism
of commutative Hopf algebras whose relative spectrum is the composite
\[
\operatorname{Spec} R[M] \xrightarrow{\ \sim\ } D(M) \xrightarrow{\ f\ } G
  \xrightarrow{\ \sim\ } \operatorname{Spec} \mathcal{O}(G)
\]
of `(Diagonalizable.hopfSpecIso R M).hom`, `f` and `(hopfSpecIso G).inv`. It is the `unop`
of the preimage of this composite under the full faithfulness of the relative spectrum
functor `hopfSpec R` on commutative Hopf algebras (Mathlib's `hopfSpec.fullyFaithful`). Its
underlying map `(diagonalizablePullback f).hom` is a bialgebra homomorphism
`hopfAlgebra G →ₐc[R] AddMonoidAlgebra R M`; this is the \(r\) of the next section.

`hopfSpec_map_diagonalizablePullback f` states that `(hopfSpec R).map` of
`(diagonalizablePullback f).op` equals this composite.

The coordinate map and its spectrum identity use `CompleteLocalDeformation.diagonalSourceCoordinateMap` and `diagonalSourceCoordinateMap_spec` from `Langlands.GroupScheme.Torus.DiagonalizableSourceCoordinates`.

## Centrality

`isCentral_diagonalizablePullback` states: if `IsCentral f`, then
`GroupAlgebraComodule.IsCentral (diagonalizablePullback f).hom`. Explicitly, with
\(r\) = `(diagonalizablePullback f).hom`, \(\Delta\) the comultiplication of
\(\mathcal{O}(G)\) and \(\operatorname{swap}\) = `TensorProduct.comm`, this is the identity of
linear maps
\[
\operatorname{swap} \circ (\mathrm{id} \otimes r) \circ \Delta = (r \otimes \mathrm{id}) \circ \Delta
  \quad : \mathcal{O}(G) \to R[M] \otimes_R \mathcal{O}(G).
\]
Geometrically, \((r \otimes \mathrm{id}) \circ \Delta\) is the coaction of the action
\((t, g) \mapsto f(t)\,g\) of \(D(M)\) on \(G\) by left translation through \(f\), and
\(\operatorname{swap} \circ (\mathrm{id} \otimes r) \circ \Delta\) that of
\((t, g) \mapsto g\,f(t)\) by right translation; the identity says that these actions agree,
which is the centrality of \(f\).

### Use

Results on centres are stated as group-scheme centrality: for instance
`Langlands.Covering.BrylinskiDeligne.isCentral_dualCentreHom` states that the embedding
`dualCentreHom Q n k` of the diagonalizable group \(D(Y_{Q,n}/Y^{\mathrm{sc}}_{Q,n})\) into the
dual group of a Brylinski–Deligne cover is central, and its source is
`Diagonalizable.groupScheme` on the character group \(Y_{Q,n}/Y^{\mathrm{sc}}_{Q,n}\)
(`Langlands.Covering.Dual.modifiedDualCentreLattice`), which can have torsion. For such a
homomorphism into a group scheme with an `IsAffine` instance on its underlying scheme, `isCentral_diagonalizablePullback` gives the
hypothesis `IsCentral r` on the coordinate map. That hypothesis is the one under which the
central double twist of a commutative Hopf algebra \(H\) along a bialgebra homomorphism
\(r : H \to R[M]\) is formed: the twists act through the weights of the coaction
\((r \otimes \mathrm{id}) \circ \Delta\) (`GroupAlgebraComodule.coaction`), and under
`IsCentral r` the comultiplication of an element of weight \(m\) has weight \(m\) in both
tensor factors (`GroupAlgebraComodule.rTensor_weightProj_comul` and
`GroupAlgebraComodule.lTensor_weightProj_comul`). With this module the construction applies
to \(H = \mathcal{O}(G)\).

## Provenance

The definition and both theorems are derived from the Library results named on this page and
from the full faithfulness of Mathlib's relative spectrum functor `hopfSpec R` from
commutative Hopf algebras over \(R\) to group schemes over \(\operatorname{Spec} R\)
(`hopfSpec.fullyFaithful`). No statement is quoted from a source, and the page cites no
literature.

## Proofs

- `diagonalizablePullback` is defined by `hopfSpec.fullyFaithful.preimage`, and
  `hopfSpec_map_diagonalizablePullback` is `hopfSpec.fullyFaithful.map_preimage`.
- `isCentral_diagonalizablePullback`: after rewriting by
  `hopfSpec_map_diagonalizablePullback` and reassociating, the relative spectrum of
  `diagonalizablePullback f` is \(f\) precomposed with the isomorphism
  `(Diagonalizable.hopfSpecIso R M).hom` and postcomposed with `(hopfSpecIso G).inv`. It is
  therefore central by `IsCentral.comp` (precomposition, from
  `Langlands.GroupScheme.Rational.Characters`) and `IsCentral.comp_iso` (postcomposition with
  an isomorphism, here `(hopfSpecIso G).symm`, from
  `Langlands.GroupScheme.CorepresentedComultiplication`). The forward direction of
  `HopfSpecCentrality.isCentral_iff_rTensor_comul_eq` turns this into the pointwise identity
  \((r \otimes \mathrm{id})(\Delta a) = \operatorname{swap}((\mathrm{id} \otimes r)(\Delta a))\)
  for every \(a \in \mathcal{O}(G)\), and `LinearMap.ext` with the symmetry of equality gives
  the equality of linear maps defining `GroupAlgebraComodule.IsCentral`.
