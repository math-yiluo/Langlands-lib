# Rational and adelic determinant classes of SL₂: proof

`Langlands.Stabilization.Elliptic.SL2.determinant` proves
[`DeterminantStatement`](Determinant.md). It applies
`determinant_of_adelicTrace`, which derives the statement from
[`AdelicTraceStatement`](AdelicTrace.md), to the proof `adelicTrace` in
[`AdelicTraceProof`](AdelicTraceProof.md). The rational input is the proof
`conjugacy` of the field statement
[`ConjugacyStatement`](../../../Endoscopy/EllipticSL2/Conjugacy.md).

Notation: $F$ is a number field, $d\in F$ a nonsquare, $E=F[X]/(X^2-d)$
(`Extension d`), $A=\mathbb A_F$, $\bar A=A\otimes_F\bar F$, $z$ a norm-one
element of $E$ with nonzero imaginary part and $\gamma$ = `embed d z`.
As in the statement, $D_F$ = `FieldLabels d` and $D_A$ = `IdeleLabels d`.

## From labelled fibres to classes

`exists_classesEquiv` is the descent used twice. Let $\varphi:G\to H$ be a
group homomorphism, $w$ a conjugacy class of $H$ and $\ell:G\to Q$ a map.
Suppose that for $x,y$ with $[\varphi x]=[\varphi y]=w$ one has
$\ell x=\ell y$ iff $x$ and $y$ are conjugate, and that every $q\in Q$ is
$\ell x$ for some $x$ with $[\varphi x]=w$. Then there is a bijection from the
classes $c$ with $\varphi(c)=w$ to $Q$ whose value at $c$ is $\ell x$ for
**every** representative $x$ of $c$.

## Sections and matrix coordinates

For the group scheme `group F` of SL₂ over $\operatorname{Spec}F$:

* `sectionEquiv`: pulling a section back to the affine test scheme
  $\operatorname{Spec}F$ (`extendSection F G F`) is bijective, because the
  map from that test scheme to the terminal object is an isomorphism.
* `extendSection_eq`: extending a section to an algebra $R$ is the
  point map along `Algebra.ofId F R` applied to its $F$-point.
* `coordinates_map`: the matrix coordinates `coordinates` commute with the
  point map of an algebra homomorphism $f$ and `SpecialLinearGroup.map f`.
  This is `Corepresented.affinePointsEquiv_naturality`.
* `rationalCoordinates` identifies the sections with $\mathrm{SL}_2(F)$, and
  `coordinates_extendSection` gives the coordinates of the extension of a
  section to $R$ as the image in $\mathrm{SL}_2(R)$ of its rational matrix.

## Norms and idelic labels

* `range_tensorNormUnits`: the norms of units of $E\otimes_F A$ under
  `Langlands.Algebra.tensorNorm` are the norms of units of
  $A[X]/(X^2-d)$ (`Extension (diagonal F d)`). The proof swaps the tensor
  factors with `Algebra.TensorProduct.comm` and then applies
  `quadraticBaseChange`, `Algebra.norm_eq_of_algEquiv` and
  $\iota(0)=0$ for $\iota:F\to A$.
* `ideleLabel_eq_one_iff` (first clause). The label of $t$ is trivial iff
  `Artin.nyllIdeleEquiv.symm t` is an idèle norm from $E$. By
  `Artin.equivAdeleRingUnits_norm` this says that $t$ is the image of a unit of
  $\mathbb A_E$ under `ideleNorm`. By `numberFieldAdeleTensorEquiv` and
  `numberFieldAdeleTensorNormUnits_eq` it is then a tensor norm, and by the
  previous item a norm from $A[X]/(X^2-d)$.
* `ideleLabel_diagonalUnits` (second clause) follows from
  `Artin.nyllIdeleEquiv_principalIdele`. By the definition of
  `principalQuadraticNormClassEquiv`, `toIdeles d` sends the class of $k$ to the
  class of its principal idèle.
* `ideleLabel_inv` (third clause): for $t\in A^\times$ the norm of
  $t\in A[X]/(X^2-d)$ is $t^2$ (`Algebra.norm_algebraMap_of_basis` with
  `QuadraticAlgebra.basis`). So $t^2$ has trivial label, and the label of
  $t^{-1}$ equals that of $t$.
* `normClassMap` is the map $A^\times/N\to D_A$ induced by the label. Here
  $N$ is the norm subgroup of $A[X]/(X^2-d)$. By the first clause it is
  injective (`normClassMap_injective`). It is surjective because
  `Artin.nyllIdeleEquiv` is bijective (`normClassMap_surjective`).
* Signs. `quadraticIdeleNormClassSign_average` gives `sign_cases`: the sign is
  $1$ on classes with a principal representative and $-1$ on the others.
  By `hasPrincipal_iff`, a class has a principal representative iff it lies in
  the image of `toIdeles d`. `toIdeles_injective` holds because
  `principalQuadraticNormClassEquiv` is a bijection. For
  `exists_sign_eq_neg_one`, the Galois group of $E/F$ has two elements. By
  `quadraticIdeleNormObstruction_surjective`, some idèle has nontrivial
  obstruction. By `quadraticIdeleNormObstruction_eq_one_iff` and
  `hasPrincipalNormClassRepresentative_mk_iff`, its class has no principal
  representative.

## The two fibres

* `rational_fibre_iff`: the extension of a section $x$ to $\bar F$ lies in
  `geometric z` iff the trace of `rationalCoordinates x` is the trace of
  $\gamma$. Matrix coordinates over $\bar F$ and
  `coordinates_extendSection` reduce this to conjugacy in
  $\mathrm{SL}_2(\bar F)$, which is the first clause of `ConjugacyStatement`.
* `adelic_fibre_iff`: the image in $\bar A$ of an adelic point $x$ lies in
  `fromClosure` of `geometric z` iff the trace of its coordinates is the trace
  of the diagonal image of $\gamma$. Matrix coordinates over $\bar A$ and
  `coordinates_map` for both tensor inclusions reduce this to conjugacy in
  $\mathrm{SL}_2(\bar A)$. The two composite maps $F\to\bar A$ agree. The
  first clause of `AdelicTraceStatement` then applies.

## The labels

* `labels_nonempty`. Over $F$, take the label of the third clause of
  `ConjugacyStatement` on the trace fibre, with value $1$ off the fibre. Its
  separation property and surjectivity feed `exists_classesEquiv` for the
  extension map to $\bar F$. Over $A$, take `normClassMap` after the label of
  `AdelicTraceStatement`. Its separation property survives because
  `normClassMap` is injective, and it is surjective. The same descent applies
  to the map to $\bar A$. The specifications then follow. A representative
  lies in the trace fibre, so a transporter exists by the second clauses. Its
  determinant gives the label by the clauses on transporters of the two
  statements.
* `labels_subsingleton`: on each class both bijections of any `Labels z` take
  the value $\det g$ for a transporter $g$ of a representative, so they are
  equal.
* `adelic_localize`: let $g$ carry $\gamma$ to the matrix of a representative
  $x$ of $c$. Its diagonal image carries the diagonal image of $\gamma$ to the
  coordinates of the localization (`transports_map`,
  `coordinates_extendSection`). Its determinant is the principal idèle of
  $\det g$ (`Matrix.GeneralLinearGroup.map_det`), so the second clause
  gives `toIdeles d` of the rational label.
* `localize_injective` follows from `adelic_localize`, `toIdeles_injective`
  and injectivity of the rational bijection.
* `labels_props`. An adelic class lies in the image of localization iff its
  label lies in the image of `toIdeles d`, by `adelic_localize` and the two
  bijections. The sign facts above then give the criterion with a unique
  preimage, the class of sign $-1$ and the character average
  (`Set.indicator_of_mem`, `Set.indicator_of_notMem`).
