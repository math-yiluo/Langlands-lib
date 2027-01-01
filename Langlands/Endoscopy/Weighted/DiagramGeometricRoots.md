# Centralizer roots and the geometric linear product

Use a root chart over a normed extension \(K\) of a nonarchimedean
local field and an extension \(\Omega/K\). For a `RootShift` and a
geometric character evaluation \(e\) over \(\Omega\), `Centralizer`
requires the folding formulas, `HasDiagramCentralizerRoots` at \(e\)
and equality of the images of the torsion values with the values of
the selected norm characters at \(e\). The root and coroot formulas
are the inputs of `DiagramFolding`, from Waldspurger, *L'endoscopie
tordue n'est pas si tordue, intégrales orbitales*, May 2006 manuscript,
§3.3, pp. 27–28 and §3.5, pp. 30–31.

The restriction of an indivisible representative and its double
require torsion values \(1\) and \(-1\), respectively. To see this,
lift the centralizer root to a signed ambient root. For the single
restriction use equality of periods in that fibre to identify the
norms. For the double use `norm_double`. In each case equality in
\(\Omega\) detects equality in the root field.

Assume now that \(K\) has characteristic zero. The two signs exclude
each other, so each direction represents at most one centralizer root.
For a represented root, `active_iff` tests the dual parameter on its
included coroot. In the multipliable single case this uses the square
of the dual norm. Consequently `index` on `LieIndex` is injective.
If the chart action preserves the set of restricted roots, its image
is exactly the active symmetric indices. The reverse inclusion uses
`active_root` with the composite embedding into \(\Omega\), followed
by uniqueness of the covering orbit.

For an affine torus, suppose its tangent evaluations after extension
to \(\Omega\) are obtained by projecting a centralizer coordinate
\(Z\). Then `lieValue_eq` identifies the corresponding rescaled
differential with the specified root evaluated at \(Z\). The multiplier
is the orbit length for the single restriction and half that length
for the double. Under `IsDiagramSplitting` and the first coordinate
identity, `lieValue_split` makes this comparison on the second side for
every last central coordinate, since roots vanish on the center.

Finally, under the action hypothesis above, assume the linear product
is nonzero and the asymmetric characters are trivial on nonzero
arguments. `product_eq` reindexes the product by `LieIndex`. Inactive
terms are one by definition, and nonvanishing ensures the asymmetric
terms have nonzero arguments. This is the linear calculation for the
explicit factors of Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.2.2, pp. 32–33, with the conventions of
`DiagramGeometricProduct`.
