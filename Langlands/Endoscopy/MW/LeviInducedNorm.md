# Realizing a norm on a prescribed endoscopic group

`Langlands.Endoscopy.MW.LeviInducedNormStatement` makes the norm
construction of Mœglin and Waldspurger, volume 1, I.1.7–10, available
for simultaneous choices of groups as in I.3.3, page 60 after (1).

Work in characteristic zero, with dense image of the Weil group in the
absolute Galois group and finite geometric outer order of the twist. Fix
an ambient matrix chart, a datum and a `PinnedMatrixModel` of its
extension. For **every** matrix norm using that model there exists an
endoscopic space realizing its geometric chart. Thus one can first pick
models that exhibit a Levi inclusion and then use the norm construction
on those same models.

`SpaceNorm.Realization` packages Weyl compatibility, the Galois squares,
independence of the choice of origin and equivariance of the norm image.
The space is induced by the restriction to the centre. It admits coordinates
with the geometric class map. A rational restriction exists exactly when
there is a Galois-fixed point. Each such point supplies a geometrically
inner twist and rational norm data with the prescribed chart and image
(`AtFixed`), including full Galois descent of the norm diagram.
