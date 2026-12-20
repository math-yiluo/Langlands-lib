# The quadratic obstruction on rational and adelic classes of SL₂

Take $F$ a number field, $E=F(\eta)$ with $\eta^2=d$ nonsquare in $F$,
$A=\mathbb A_F$ and $z=a+b\eta$ of norm one with $b\ne0$. Let
$\gamma=\left(\begin{smallmatrix}a&b\\db&a\end{smallmatrix}\right)$.
The element `geometric z` is the conjugacy class of this matrix in the
$\bar F$-points of `SpecialLinear.groupScheme (Fin 2)`. This uses the
matrix equivalence `coordinates` on affine points, also used over $F$
and $A$. We keep the [rational and adelic class sets](../AdelicFibre.md)
of this geometric class, with their diagonal map $\ell$ (`localize`).

## Norms and representatives

`FieldLabels d` and `IdeleLabels d` are respectively
$$
 D_F=F^\times/N_{E/F}(E^\times),\qquad
 D_A=I_F/N_{E/F}(I_E).
$$
Here $I_F$ denotes the restricted product of the local multiplicative
groups. `ideleLabel d` takes the class in $D_A$ after converting an
adele-ring unit by `Artin.nyllIdeleEquiv.symm`. `DeterminantStatement`
requires that its kernel be exactly the determinant norms of units in
$A[X]/(X^2-d)$. This is the comparison with
[the adelic trace fibre](AdelicTrace.md). It follows by scalar extension
of the quadratic algebra and the norm comparisons
`numberFieldAdeleTensorNormUnits_eq` and `Artin.equivAdeleRingUnits_norm`.
On diagonal units the label is `toIdeles d` applied to the field class,
using `principalQuadraticNormClassEquiv`. The label is unchanged by
inversion. Thus $g\gamma g^{-1}$ and the convention $h^{-1}\gamma h$
with $h=g^{-1}$ give the same determinant label.

`Labels z` consists of two bijections from the rational and adelic class
sets to $D_F$ and $D_A$. On **each** representative $y$ the specifications
require a transporter and prescribe the class of $\det g$ for **all**
$g$ with $g\gamma g^{-1}=y$. The statement requires existence and
uniqueness of these bijections and commutation with $\ell$ and `toIdeles`.
The [field](../../../Endoscopy/EllipticSL2/Conjugacy.md) and adelic trace
parametrizations give the two bijections by descent to conjugacy classes.

## Obstruction and multiplicity

Let $q$ denote the adelic label and $\chi$ the nontrivial quadratic
character on $D_A$ obtained from the arithmetic Artin map. This is `sign d`,
using [quadratic idèle norm classes](../../../ClassFieldTheory/Global/QuadraticIdeleNormObstruction.md).
The statement requires injectivity of $\ell$, the occurrence of sign $-1$ and
$$
 \chi(q(y))=1\iff \exists!\,c,\quad \ell(c)=y,\qquad
 \frac{1+\chi(q(y))}{2}=\mathbf 1_{\operatorname{im}(\ell)}(y).
$$
The cyclic Hasse norm theorem yields injectivity. Quadratic reciprocity in
idèle class form identifies principal norm classes with the kernel of
$\chi$. This gives the rational multiplicity and the two-term character
average. Comparison of this arithmetic sign with the general obstruction
on the dual torus is a separate assertion.

## Sources

* Labesse–Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`, SHA-256
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §2, pp. 728–729, §5, pp. 755–757. The determinant subgroup is $\{1\}$
  in the two quotients on p. 757. Equations (5.7) and (5.8) and the
  character average on p. 756 give the interpretation for SL₂.
* Kottwitz, *Stable trace formula. Elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`, SHA-256
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §6.1, p. 381 and §9.6, (9.6.1)–(9.6.5), pp. 394–395, for the two
  geometric fibres, the count and the normalization of the average.
