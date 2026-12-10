# The norm and multiplier scheme

Let \(F/k\) be a finite extension and \(E/F\) a separable quadratic
extension. `restrictedNormMultiplierGroupScheme` is the group scheme over
\(k\) cut out by \(x\bar{x}=(1\otimes c)^n\), with \(x\) a unit in the
extended center and \(c\) a ground-ring unit. It is the kernel of the
homomorphism from
\((\operatorname{Res}_{F/k}\operatorname{Res}_{E/F}\mathbf G_m)\times\mathbf G_m\)
to \(\operatorname{Res}_{F/k}\operatorname{Res}_{E/F}\mathbf G_m\) defined by
\((x,c)\mapsto x\bar{x}/(1\otimes c)^n\).

For a test scheme \(T\) over \(k\), let \(R=\Gamma(T,\mathcal O_T)\).
The point equivalences for Weil restriction and the multiplicative group
give the two unit groups
\((E\otimes_F(F\otimes_k R))^\times\) and \(R^\times\).
Tensoring a coefficient map preserves scalar inclusion and commutes with
quadratic conjugation, so the displayed formula defines a natural
homomorphism on these unit groups. The group-scheme homomorphism is obtained
from this natural family using `GroupScheme.homOfPoints`.

`restrictedNormMultiplierPointsEquiv` applies `GroupScheme.kernelPointsEquiv`
and identifies the point kernel with `restrictedNormMultiplierTarget`.
`restrictedNormMultiplierPointsEquiv_naturality` shows that this identification
intertwines restriction along maps of test schemes with the coefficient map
`restrictedNormMultiplierTargetMap`.
