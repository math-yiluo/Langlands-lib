# Preparation from convergence in even orthogonal type

`evenPreparation` proves `EvenPreparationStatement` at all universe levels.

## Instances on the field

From the topological data of the given $p$-adic field the proof takes its topology, valuation and nonarchimedean local field structure. Characteristic zero comes from the algebra structure over $\mathbb Q_p$ (`Algebra.charZero_of_charZero`), and the field is Hausdorff as a finite-dimensional space over itself (`t2Space_of_finiteDimensional`). These are the instances that the statement fixes with `letI`.

## The existential instances and the existence of distributions

- `evenAction` (in `Langlands.Endoscopy.Generic.EvenActionProof`) gives local compactness and second countability of `evenPoints m d`, the module topology on `lieSpace m d`, continuity of the adjoint action, its commutation with scalars, and right invariance of every Haar measure.
- `adjointLocal` (in `Langlands.Endoscopy.Generic.AdjointLocal`), applied to `evenPoints m d` as a subgroup of the invertible matrices, gives `NonarchimedeanGroup` and `TotallyDisconnectedSpace`.
- At each nilpotent $y$, the first conclusion of `evenNilConvergence` (in `Langlands.Endoscopy.Tempered.EvenNilConvergenceProof`) gives a quotient orbital distribution. This is the first conjunct of the conclusion.

## The prepared germ

For the prescribed nilpotent $X$ and quotient orbital distribution $R_0$, `evenGermOrbits` (in `Langlands.Endoscopy.Generic.EvenGermOrbitsProof`) takes the existence result above as a hypothesis. It returns a finite family $x$ of regular representatives with $x(a_0)=X$, lower representatives $z$, an invariant map $\chi$ and a `CharacterGerm` $D$ with regular dimension $2m(m+1)$ and $D.\mathrm{regular}(a_0)=R_0$. The proof keeps $x$, $\chi$, $D$, the matrix conditions on the representatives, the fiber identity for $\chi$, the dimension and the normalization at $a_0$. It does not use the separation of distinct lower orbits.

`GermPreparation` then follows from `orbitalModel` (in `Langlands.Endoscopy.Generic.OrbitalModelProof`). Its inputs are the continuity and invariance of $\chi$ and the covering of the fiber by the regular and lower orbits. It also uses closedness of the fiber minus each regular orbit, separation of the regular orbits from each other and from the lower orbits, the quotient orbital distributions $D.\mathrm{regular}$ and $D.\mathrm{lower}$, and the modulus identities `OrbitModulus` at the regular and lower dimensions.
