# Signed block weights and determinant valuations

`Langlands.Endoscopy.GenericIntertwining.ClassicalSignedExponentStatement`
specifies how to use the same block weights in a torus calculation and in a
twist of an inducing representation. This is an internal compatibility
statement for the p-adic models in the product formula of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Proposition 1.7.2 and §A.6. The formula below uses the Library's signed
coordinates and block conventions.

Let $F$ be a finite extension of $\mathbf Q_p$, with residue cardinality
$q_F$. For a row $j$ let $\ell_j$ be its cut label and $b(j)$ its
`coordinateBlock` in `SelfDualBlocks.shape`. A level $a$ assigns an
integer to each absolute torus coordinate. For **any** family of lattice
vectors $w_b$ indexed by blocks, assume the two conditions

* $w_{b(j)}(i)=\mathbf 1_{a_i=-\ell_j}-\mathbf 1_{a_i=\ell_j}$ for
  every row $j$ and coordinate $i$,
* each $w_b$ belongs to the split center lattice of the specified Levi.

For each uniformizer $t\in F^\times$ the conclusion is
`ArthurNormalization.ExponentsMatch`. In detail, for every split central
cocharacter $x$ there is a Levi element $m$ whose frame matrix is the
diagonal torus element at $x$ and the image of $t$. For **all** complex
block parameters $z$ the value of `unramifiedCharacter` at that element is

$$
\exp\left(-\sum_b z_b H_b(m)\log q\right)
=\exp\left(-\sum_b z_b\langle w_b,x\rangle\log q_F\right).
$$

Here $H_b$ takes the normalized order of the determinant of block $b$.
The pairing is the integer dot product in the absolute coordinates of
the frame. The four clauses use the following data.

* For $\mathrm{Sp}_{2n}$ and $\mathrm{SO}_{2n+1}$, a cut $c$ determines
  the labels `SplitBC.cutLabel b c` in the corresponding family $b$.
  Use `BC.frame`, the level vector and split center of `BC.level b c`,
  `splitBCBlockValuation` and $q=q_F$.
* For either parity of the quasi-split unitary group, take a quadratic
  extension $E/F$ of p-adic fields compatible with the $\mathbf Q_p$
  structures. Use the same cut labels and `Unitary.frame` over $E$.
  The level is the negative of the label on **every** row. Use the
  split center of `Unitary.level`, `unitaryBlockValuation` over $E$ and
  $q=q_E$.
* For $\mathrm{SO}_{2m+2}$, let $d\in F^\times$ be the discriminant
  parameter and take a root $r$ of $d$ in a characteristic zero field
  $K$ over $F$. For a standard flag $s$, use the symplectic cut labels
  of `cells s`, the level vector and split center of `Even.level s r`,
  `Even.frame` over $K$, `evenOrthogonalBlockValuation` and $q=q_F$.
* For the full $\mathrm O_{2m+2}$ with the same field and root data,
  assume `Even.FullParabolicStatement`. The labels and level vector are
  those of the preceding clause for `Even.stableFlag s`, which erases
  the wing when the last cut equals $m$. The split center is that of
  `Even.fullLevel s r` for the original flag. Use `Even.fullFrame`,
  `fullOrthogonalBlockValuation` and $q=q_F$.

This implication leaves existence, membership in the split center and
detection of nonzero restricted coroots to separate arguments. It can be
applied directly to a family constructed for detection. It makes no claim
about the partition of nilradical weights.
