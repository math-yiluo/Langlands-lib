# Preimages, rigidity and the outer transport bijection

`GaloisTransfer.endoscopicPairCorrespondenceReduction` proves the implication
in `EndoscopicPairCorrespondenceReductionStatement`. The argument for
Kottwitz (1986), Lemma 9.7, pp. 396–397, uses only the comparison clauses
for existing triples and finiteness of the outer group of the first datum.
`PairCorrespondence.of_comparison` takes precisely these inputs, with the
ambient group connected reductive. In the reduction, quasi-splitness implies
this last condition and the given dual model witnesses nonemptiness.

## Comparing two preimages

Fix the regular pair $p=(\gamma_0,\kappa)$ and its chosen representative on
an ambient torus $T$. For a strongly regular elliptic representative $r$ in
$A$, keep the matrix $x$ in the admissibility relation visible.
`Witness` records an isomorphism $f$ of its torus with $T$, carrying the point
to the chosen one, admissibility via $x$, and a lift $u$ of $\kappa$ on the
dual of $T$ with image $x s_A x^{-1}$. Existence of such an $x$ for the
chosen representative of a class is `ComesFrom`. Conversely a witness for
any representative supplies `HasStrongImage` by base change of the represented
centralizer at the ambient point.

`Witness.parameter` conjugates the embedded dual torus and the individual
Galois lifts from `GaloisEllipticTriple.exists_lift_embed` by $x$. The pullback
by $f$ commutes with Galois. Thus `pairExtensionComparison` applies to witnesses
with matrices $x,y$ for $A,B$, since the lifts have the same restriction
$\kappa$. It gives an isomorphism of the full data via $y^{-1}x$. No
multiplicativity in the choice of Galois lifts is used.

Two facts about witnesses in a single triple control the effect on classes.

* If $x^{-1}y$ belongs to the endoscopic dual group, the composite of the
  first torus identification with the inverse of the second is induced by
  geometric conjugation, by the `compare` field of the dual model. It carries
  the first point to the second. This proves equality of stable classes.
* For the same representative, admissibility of the two maps gives a
  geometric conjugation comparing them on $T$. It fixes the ambient point.
  Since $T$ represents the centralizer, the conjugation is the identity on
  $T$. Cancelling its inclusion shows equality of the geometric torus maps.
  Hence $xy^{-1}$ centralizes the dual torus and lies in it by
  self-centralization. Conjugating back and taking the inverse gives
  $x^{-1}y$ in the endoscopic dual group. This is `Witness.rigid`.

## Transport and uniqueness

Suppose $e$ realizes a matrix $a$ from $A$ to $B$. Its comparison of tori
uses a correction $d$ in the target dual group. `strongRepresentativeTransport`
gives the corresponding strongly regular elliptic representative in $B$.
The new witness has matrix $x(da)^{-1}$. Indeed $q=da$ takes $s_A$ to
$c s_B$ for a central $c$. Write $c$ as the image of a dual torus point
$\zeta$. Then $\zeta^{-1}u$ works for $s_B$ and still restricts to $\kappa$
by `dualModelCentre`. This change of torus maps and lifts is `Witness.move`.
The same lemma, applied to the descended torus comparison of two stably
conjugate representatives (`StrongDescent.exists_descent`), changes the
representative at the cost of right multiplication by a target dual element.

In particular, for $a=y^{-1}x$ the transported matrix differs from $y$ by
right multiplication by a target dual element. The first comparison above
shows that any realization carries the given stable class to the second.
Conversely transport along an isomorphism carrying the class, followed by a
change to the chosen representative, supplies a witness there. If two
realizations via $a,a'$ carry the class to the same target, compare these
witnesses on that common representative by rigidity. Removing their two
right factors gives $a'a^{-1}$ in the target dual group, hence in
`outKernel`. The comparison hypothesis gives `InnerRelated`, the rational
adjoint ambiguity.

## Graph on the outer group

For each element of `A.D.Out`, choose a representative in `A.D.aut`,
a rational realization, and its image class. The transport argument puts
this class in `PairFibre`. If two representatives give the same quotient
element, their quotient belongs to `outKernel`. The realizations are inner
related, so their images are geometrically conjugate and the target classes
coincide. This proves that the chosen function has exactly the graph
`OuterTransport`. Conversely, equal target classes force equality in the
quotient by rigidity. Every class in the fibre occurs by the preimage
criterion with $B=A$. The resulting equivalence transfers finiteness and
identifies the two `Nat.card` values.
