# Imaginary phases and finite-length constituents

The phase in `Generation.twistClass` is evaluated on the ambient twisted height. The homomorphism `ambientCharacter X d t` is precisely this phase as a character with values in complex units. It uses `heightCharacter` with the linear map of the height chart in the coordinates $d$ and parameter $t$. The ambient twisted height has origin zero.

## Recognizing a difference of inducing characters

Take an ordinary rational parabolic pair $A$ of the source group and two unitary characters $\xi,\zeta$ of its Levi points. If they agree on the kernel of `supportHeight A X.α` and $d$ identifies the height image with a full lattice $\Lambda$, `exists_ambientCharacter` gives $t$ such that
$$
  \operatorname{ambientCharacter}(X,d,t)(m(x))\,\xi(x)=\zeta(x)
$$
for every Levi point $x$, where $m$ denotes the Levi embedding. No compatibility of the parabolic with the ambient automorphism is imposed.

The ratio is trivial on the kernel of the Levi map into the lattice. `Group.UnitaryCharacterExtension.exists_unitary_extension`, applied with trivial auxiliary homomorphism, extends it to a unitary character of the lattice. To realize that character by a phase, choose a real basis generating the lattice over the integers. `Schwartz.TorusCoordinates.torusHomeo` supplies a parameter having the prescribed circle values on those basis vectors. Writing a lattice point as an integral linear combination gives agreement everywhere.

## Passing to classes of pairs

`origin_scalar` starts from an irreducible tempered pair $(\pi,A)$ and an ordinary equivalence $e$ to a representation with an invertible operator $B$ satisfying the same twisted intertwining equation. Then $e^{-1} B^{-1} e A$ commutes with the ordinary action because the two twisting factors cancel. Admissible Schur gives a scalar, necessarily nonzero by invertibility and nontriviality. Thus $e A = c B e$. Composing the witnesses in `twistClass` with $e$ and multiplying their scalars gives inclusion of twist classes. Applying the inclusion in both directions gives equality for equivalent irreducible pairs on the ordinary side. Independently, `twistClass_imaginary` translates the parameter in the class by $t$ or $-t$ to show that an imaginary twist leaves the class unchanged.

`finite_twistClass` applies these facts to any indexed family of irreducible tempered pairs whose members each admit some imaginary twist occurring as an ordinary subquotient of one fixed finite-length smooth representation. Fix a composition series of that representation. `simpleSubquotientFactor` matches each twisted member with a factor, using preservation of irreducibility under twisting. Two members matched with the same factor give equal classes by the preceding arguments. A choice of one representative for each attained factor index therefore suffices to cover the range of twist classes.
