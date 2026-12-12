# The fibers of conjugation of a lifted semisimple slice

The map `kpTranslatedSlice` multiplies a lift of the affine slice
\(1+Y\) by the chosen lift \(s\) of the semisimple center. If two
conjugated slice points project to the same point, the projected
transporter lies in the units of the fixed algebra by the two-point
transporter condition. Equivariance and the projected affine slice
formula identify the two slice coordinates under its conjugation.
If the points agree in the cover, the transporter centralizes \(s\).
Conversely, equivariance of the slice lift shows that every such
centralizing transporter gives equal points. Thus
`kpTranslatedSlice_fibers` describes the fibers by a diagonal action
of the lift centralizer.

If a central kernel translate of the saturation meets the saturation,
the same argument identifies a transporter that conjugates \(s\) to its
translate. Conjugation by the projected transporter acts on every slice
coordinate. It therefore takes the entire translated saturation onto the
original saturation.

The argument uses the equivariant exponential lift and the semisimple
descent geometry in Wen-Wei Li, *La formule des traces pour les revêtements
de groupes réductifs connexes II. Analyse harmonique locale*, §4.2,
pp. 818–820.
