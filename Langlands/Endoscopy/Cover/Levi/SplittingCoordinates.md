# From the absolute projection to finite splitting coordinates

Let $K/F$ be finite Galois, with a chosen $F$-embedding in
$\Omega=\overline F$, expressed by the algebra structure and scalar tower.
Let $\rho:W\to\operatorname{Gal}(\Omega/F)$ be continuous. The following
maps are in the namespace `SplittingCorrespondence`.

* `projection K ρ` is the continuous restriction to $K$, using
  `Cover.continuous_finiteWeilMap`.
* For $A\le W$, `artin K ρ r A` uses the field $E$ fixed by the image of
  $A$ in $\operatorname{Gal}(K/F)$. Write $j:E\hookrightarrow\Omega$ for
  its embedding. On the subgroup fixing $j(E)$ it uses
  `TorusLLC.extensionReciprocity j r`, followed by inclusion of $E^\times$
  into $K^\times$. Outside that subgroup the value is $1$. In particular
  this defines a single map on pairs $(A,v)$ without reference to a torus
  or to labels.
* For $T$ split by $K$, let $i:X_*(T_K)\to X_*(T_\Omega)$ be
  `cocharacterLattice.towerExtension`. It is bijective by
  `towerExtension_bijective`. `liftDual` sends $a$ to $a\circ i^{-1}$.
  Each coordinate is continuous by the evaluation topology.
  `liftDual_eval` uses inverse cancellation to recover $a(\nu)$ at
  $i(\nu)$. `liftDual_smul` checks equivariance by writing an arbitrary
  cocharacter as $i(\nu)$ and applying `towerExtension_galois` to the
  inverse Weil element. Thus `liftCocycle` applies `liftDual` pointwise
  to a cocycle, preserving the cocycle identity and multiplication.
* `ofAbsolute K ρ A` is the homomorphism $z\mapsto A_T(\mathrm{liftCocycle}(z))$
  on each torus, with the same character on the same affine points.

`SplittingCoordinatesStatement` asserts that this construction carries a
natural ordinary correspondence to one over $K$, including surjectivity,
the fibres modulo principal cocycles and the boundedness criterion. It
also asserts bijectivity of the cocycle comparison before passing to
classes, with its evaluation formula. The statement needs no hypothesis
on the density of $\rho$ or the characteristic of $F$.

The definitions are derived from `TorusLLC.Basic`, `TorusLLC.EmbeddedExtension`
and `GroupScheme.Torus.CocharacterFieldTransport`. The application is to
T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. 148 (2026), §2 p. 1235, the ordinary induction in Lemma 3.4.4
pp. 1244–1245 and the choice of Galois group in §4.1 p. 1252, source
`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.
Restriction changes only the Galois coordinates. The Weil group and the
direction and sign of reciprocity are preserved.
