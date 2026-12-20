# Constructing the graph in arbitrary Lie group charts

`kpArchRegularGraph` proves `KPArchRegularGraphStatement`. The carrier
consists of pairs satisfying anti-genuineness, regular projected support
and the pointwise Weyl ratio formula. The support of a sum lies in the
union of the supports and scalar multiplication can only shrink support.
These facts and distributivity give the complex submodule.

The representation used to change charts is the projection to the ordinary
infinite group followed by `archimedeanGLCoordinates`. It is a local
homeomorphism to the units of the mixed matrix algebra. Apply
`kpArchMatrixChart` twice to the identity map between two atlases. Testing
it through this representation shows that the identity is smooth. This
transports smooth covering tests in either direction while keeping their
functions and compact supports unchanged.

Use `kpArchRegularSmooth` on the transported test to obtain an ordinary
kernel when the projected support is regular. Pointwise equality determines
both nested subtypes of the ordinary kernel, giving uniqueness. For a
general anti-genuine test use `kpArchRegularApproximation` in the lifted
atlas and transport its covering tests back. The membership conditions,
formulas, support bounds and integral limits hold for exactly the same
underlying functions.
