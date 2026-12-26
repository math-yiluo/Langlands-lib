# Preparation from convergence in unitary type

`unitaryPreparation` proves `UnitaryPreparationStatement` at all universe levels.

## Instances on the extension

The statement equips the quadratic extension `Extension a` with the spectral norm `LocalField.FiniteExtension.normedField`. The proof also takes the valuation (`LocalField.FiniteExtension.valuativeRel`) and the nonarchimedean local field structure (`LocalField.FiniteExtension.isLocalField`) of the extension. This makes the extension a Hausdorff nonarchimedean local field.

## The existential instances and the existence of distributions

- `unitaryAction` (in `Langlands.Endoscopy.Generic.UnitaryActionProof`), applied in size $n+1$, gives local compactness and second countability of `groupOf (conjugation a) (n+1)`. It also gives the module topology over $F$ on `lieSpace a (n+1)`, continuity of the adjoint action, its commutation with scalars of $F$, and right invariance of every Haar measure.
- `adjointLocal` (in `Langlands.Endoscopy.Generic.AdjointLocal`), applied to `groupOf (conjugation a) (n+1)` as a subgroup of the invertible matrices over the extension, gives `NonarchimedeanGroup` and `TotallyDisconnectedSpace`.
- At each nilpotent $y$, the first conclusion of `unitaryNilConvergence` (in `Langlands.Endoscopy.Tempered.UnitaryNilConvergenceProof`) gives a quotient orbital distribution. This is the first conjunct of the conclusion.

## The prepared germ

For the prescribed nilpotent $X$, the transpose of an `upper t` matrix with all $t_k\ne0$, and its quotient orbital distribution $R_0$, `unitaryGermOrbits` (in `Langlands.Endoscopy.Generic.UnitaryGermOrbitsProof`) takes the existence result above as a hypothesis. It returns a finite family $x$ of regular representatives with $x(a_0)=X$, lower representatives $z$, an invariant map $\chi$ and a `CharacterGerm` $D$ with regular dimension $(n+1)n$ and $D.\mathrm{regular}(a_0)=R_0$. The proof keeps $x$, $\chi$, $D$, the matrix conditions on the representatives, the fiber identity for $\chi$, the dimension and the normalization at $a_0$. It does not use the separation of distinct lower orbits.

`GermPreparation` then follows from `orbitalModel` (in `Langlands.Endoscopy.Generic.OrbitalModelProof`). Its inputs are the continuity and invariance of $\chi$ and the covering of the fiber by the regular and lower orbits. It also uses closedness of the fiber minus each regular orbit, separation of the regular orbits from each other and from the lower orbits, the quotient orbital distributions $D.\mathrm{regular}$ and $D.\mathrm{lower}$, and the modulus identities `OrbitModulus` at the regular and lower dimensions.
