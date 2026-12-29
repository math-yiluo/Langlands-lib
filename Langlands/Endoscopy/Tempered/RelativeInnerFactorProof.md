# Comparing the relative inner factors on exponential diagrams

The theorem `relativeInnerFactor` proves
[`RelativeInnerFactorStatement`](RelativeInnerFactorStatement.md).
For the splitting choices $c,c'$ witnessing the given Lie value $v$, it gives
$$
v=\frac{c.I}{c'.I}\,\Delta_{III_1}.
$$
Here $\Delta_{III_1}$ is the group value selected by
[`deltaIIIOneRel`](../TransferFactor/InnerForm.md) on the same invariant
quotient $U$. Two steps are needed because the selection can use different
lifts from those of the Lie diagrams.

First, `ChartRows.innerComparison_of_unique` unpacks the given
[`RelativeValue`](../LieTrace/OrdinaryGeometry.md). The two lifts, torus
cochains, locally constant $U(K)$-valued cocycle, fixed dual element and
pairing value already supply the data for a group witness. The conjugation equations
in `FactorPoints.inner` supply the additional conditions on the group
points. This proves that `deltaIIIOneRel` takes its branch selecting a
witnessed value $w$.

Next, `ChartRows.relative_of_group` turns the witness for this selected $w$
back into Lie diagrams. On each side let $a,b\in S(K)$ be the images of the
original and selected lifts. They conjugate the same twisted group point
to the same toral point $z$, so $ba^{-1}$ centralizes $z$.
By `FactorPoints.centralizer`, $ba^{-1}$ belongs to the target torus.
It therefore commutes with the image of every point under the original
torus identification. Thus conjugating by $b$ induces that same
identification, as `ChartRows.FactorPoints.changeLift` shows.

The modified Lie diagrams retain $c,c'$ because only the lifts and their
conjugation proofs change. The selected cochains, cocycle and pairing now
witness the Lie value $(c.I/c'.I)w$ for the original two pairs.
`ChartRows.innerComparison_of_unique` uses uniqueness for just these
pairs to identify this value with $v$. The final theorem applies the
assumed [`RelativeValueUniqueStatement`](../LieKernel/RelativeValueUnique.md)
using `C.CarriesRoots` to obtain that uniqueness.
