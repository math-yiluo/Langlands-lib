# Proof of the linear section theorem

`simpleSections` proves `SimpleSectionsStatement` from its stated
premises. At each finite completion, use `SimpleClassicalStatement`
for the split classical, even orthogonal and unitary cases and
`SimpleSplitStatement` for the general linear case. The even orthogonal
case uses the given reflection. In the quadratic case choose the charts
provided by the unitary implication and use their block reading property
to apply the chart hypothesis. The resulting `SimpleGeometry`, together
with the given geometric transfer and row comparison, supplies `FiniteModel`.

At the source apply `HeckeIdentityTestStatement` at the full finite
level `Z.D.Kf`, using the separation from the product levels. Its test
has value one at the identity. This gives the nonvanishing required in
`SimpleGlobalStatement`. With the given joint infinite model and the
finite models above, that premise supplies reverse transfer at the
prescribed member \(e\), surjectivity of the member map and the
spectral embedding conclusion.

For the linear assertion, if \(\mathrm{im}(p)\subseteq\mathrm{im}(q)\),
split the surjection from the domain of \(q\) to its image and compose
the section with \(p\) viewed in that image. The resulting lift \(l\)
satisfies \(ql=p\) and has exactly the kernel of \(p\). Indeed,
\(ql=p\) gives one containment, and linearity of the section gives
the other.

Write \(I_d\) for the stable image map and \(T_d\) for transfer.
Apply the construction first to \(I_e,T_e\) using reverse transfer,
obtaining \(f\). Then apply it to \(T_d,I_d\) using the forward transfer
from `HeckeFamilyStatement`, obtaining \(r_d\) for every \(d\).
Define \(s(g)_e=g\) and \(s(g)_d=r_d(f(g))\) for \(d\ne e\).
Each coordinate depends linearly on \(g\) and satisfies
\(I_d(s(g)_d)=T_d(f(g))\).

The kernel equalities give \(f(g)=0\) exactly when \(I_e(g)=0\), and
for \(d\ne e\) they give \(s(g)_d=0\) exactly when \(T_d(f(g))=0\).
Thus the support of \(s(g)\) lies in the union of \(\{e\}\) with
\(\{d\mid T_d(f(g))\ne 0\}\), which is finite by `FiniteImages`
from `HeckeFamilyStatement`. This lets us restrict the codomain of
the product map to the compatible submodule. In particular, if
\(g\ne 0\) and \(I_e(g)=0\), the source is zero and the family has
support exactly \(\{e\}\).
