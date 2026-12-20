# Split presentation of the twisted Cartan bundle and regular points in every fibre

The module `Langlands.Ngo.Hitchin.ToralSpacePresentationProof` proves
`Langlands.Ngo.Hitchin.ToralSpacePresentationStatement` as the theorem
`Langlands.Ngo.Hitchin.toralSpacePresentation`. The statement isolates two
geometric facts used in Ngô, *Le lemme fondamental pour les algèbres de Lie*
(2010), §5.3 (pp. 93–94). They concern a toral twist with a compatible dilation
`E` on a scheme $S$ over a field $k$ of good characteristic, a line bundle $D$
on $S$, and a finite étale surjection $P \to S$ carrying a section of the
torsor. The first fact is that `E.twistedSpace D` has a split presentation. The
second is that the regular open `E.twistedRegular D` of `E.twistedBase D` maps
onto $S$. The two parts of the proof are independent. The auxiliary
declarations live in the namespace `Langlands.Ngo.Hitchin.ToralSpace`.

## Split presentation

The proof follows the description in the statement's page: in a torsor frame
the Cartan space is a vector space on which the scalar action has weight one,
and the coefficient bundle is obtained by descent.

* **Lattice coordinates.** Fix the basis `lattice M := Module.finBasis ℤ M`
  of the character lattice. `linearPoints` identifies a point of the split
  Cartan space `toralSpace k M` with values in a $k$-algebra $L$ with its column
  of values on the basis characters. It is built from
  `Algebra.TensorProduct.basis` and `SymmetricAlgebra.lift`. `coord f y i` is
  the $i$-th value of a point `y` of the base change of `toralSpace k M` to
  $S$. `splitPoints` is the corresponding bijection between such points and
  columns of global functions.
* **The outer action is linear.** `weightMatrix φ` is the integer matrix of
  the automorphism `φ.weightEquiv` of the character lattice. `rep k α` is the
  contragredient representation $e \mapsto {}^t W(\alpha(e)^{-1})$ of $\Theta$
  in `GL (Fin (rk M)) k`. `coord_act` shows that the outer action
  `relativeSpaceAction f α e` acts on coordinates by the matrix
  `GradeDescent.scale f (rep k α) T e`. The proof uses `toralTransport_linear`,
  which says the transport sends a linear form $d\chi$ to $d(\varphi\chi)$, and
  expands in the basis.
* **Descent.** `coordinates A` packages these coordinates read through the
  charts `A.space.chart s` of the twist as a `GradeDescent.Coordinates f ρ
  (rep k α) A.space.bundle`. Naturality comes from `coord_natural`, and the
  frame change rule from `A.space.changeFrame` and `coord_act`.
  `GradeDescent.piece_exists` (module `Langlands.Ngo.ToralTwist.FrameCocycle`)
  then supplies a descended piece `L`. This is a locally free module `L.M` of
  rank `rk M` with a universal section, which in every frame is the coordinate
  vector of `coordinates A`.
* **Weight one.** `scale_value` shows that the dilation scales every linear
  coordinate by $r$, using `ToralDilation.linear` and
  `dilateToralPoint_linear`. Hence `coord_relativeAct` and `coordinates_act`
  show that `E.spaceAction` multiplies the coordinates by the scalar.
  `eval_homogeneous` transfers this to the universal section, using
  `Piece.ext_on`, `Cocycle.map_smul` and `Cocycle.sec_smul`.
  `evaluate_bijective` shows that evaluating the universal section is
  bijective on all test schemes, since it is so in every frame by
  `GradeDescent.evaluate_bijective`. Together these give `weighted E L`, a
  `WeightedLinearization` of the dilation `ofGm E.spaceAction` with the single
  coefficient `L.M` in weight one.
* **Conclusion.** `etaleSplit` shows that `L.M` is free after pullback to the
  given finite étale surjection $P \to S$, using the frame
  `Cocycle.frame L.Q (L.B.lift s)` attached to the torsor section `s` over $P$.
  `hasSplitPresentation` applies `WeightedLinearization.hasSplitPresentation`
  together with the theorem `weightedTwist` and the line bundle twist
  `scalarTwist`.

## Every fibre meets the regular open

* `discriminant_ne_zero` shows that the discriminant
  `(rootDiscriminant k R).val` is nonzero. It is the product of the roots'
  linear forms, which are prime in good characteristic by `toralRootPrime`.
* `exists_algHom_ne_zero` shows that a nonzero element of the split Cartan
  algebra is nonzero at some point with values in an infinite domain $L$. The
  proof identifies the algebra with a polynomial ring through
  `SymmetricAlgebra.equivMvPolynomial` and applies `MvPolynomial.funext`.
* `preimage_basicOpen` shows that the point of a spectrum given by an algebra
  map $c$ pulls the principal open $D(r)$ back to the principal open of $c(r)$.
  `exists_regular_point` combines these facts. Suppose the global functions of
  a test scheme $T$ over $k$ form an infinite field. Then some morphism
  $T \to$ `toralBase k R` pulls `toralRegular k R` back to all of $T$, because
  the invariant discriminant maps to a nonzero element of the field, which is a
  unit.
* `surjective_regular` takes a point $s_0$ of $S$. By `exists_split_chart`
  (module `Langlands.Ngo.Hitchin.SplitCameralDescent`) there is an étale $Z$
  over $S$ carrying a line frame of $D$ and a torsor section, with a point $z$
  over $s_0$. Let $K$ be an algebraic closure of the residue field at $z$; it
  is infinite. The resulting morphism $W = \operatorname{Spec} K \to Z$
  receives the restricted frames. `exists_regular_point` gives a regular point
  of the split Chevalley space over $W$. Transporting it through the frame
  coordinates `E.baseCoords` gives a morphism $W \to$ `E.twistedBase D`.
  `E.preimage_twistedRegular_coords` shows that this morphism lands in
  `E.twistedRegular D`. Its image point lies over $s_0$, because
  `Scheme.fromSpecResidueField` sends every point to $z$.

`toralSpacePresentation` combines `hasSplitPresentation` and
`surjective_regular` with `discriminant_ne_zero`. The torsor section over $P$
is used only for the étale splitting. The hypothesis `Finite Θ` of the
statement is not needed.
