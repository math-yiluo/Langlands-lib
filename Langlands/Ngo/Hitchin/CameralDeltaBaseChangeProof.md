# Comparing the split cameral defect under base change

`Langlands.Ngo.Hitchin.cameralDeltaBaseChange` proves
`CameralDeltaBaseChangeStatement`. Write \(U\) and \(U_0\) for the changed
and original regular bases, and \(r : U \to U_0\) for the given map.
The proof first constructs an equivariant pullback of the split covers.
It then compares the sets of possible defect values on each geometric fibre.

## The cartesian map

`changedParameter_compares` gives a cartesian comparison of the curve
families over the parameter schemes. In `restrict`, paste this square with
`family_isPullback` for the inclusion of \(U\). The commutativity of the
square of regular inclusions allows the resulting rectangle to factor through
`family_isPullback` for the inclusion of \(U_0\). Cancelling that square gives
the cartesian comparison over \(r\), and the equality of characteristic
parameters restricts along the same lift.

In `compare_covers`, composing this parameter equality with \(C_0\to X_0\)
shows that the family map also respects the curve projections over
\(q : X\to X_0\). Apply pullback cancellation twice more. First paste the
cameral square with the base change square of \(T_0\to C_0\) and factor
through the original cameral square. Next paste the frame square with the
base change square of \(P_0\to X_0\) and factor through the original frame
square. Vertical pasting gives the desired cartesian map \(p:Y\to Y_0\)
over \(r\). Its toral and frame coordinates are the projections to \(T_0\)
and \(P_0\) of the corresponding changed coordinates.

## The action

`TorusChartBaseChangeProof.pullAction_isInvariant` supplies invariance of the
changed toral map. To check equivariance of \(p\), `intertwines` uses
`SplitCameralPairProof.coordinate_ext`. The parameter is fixed. The frame
moves by the deck transformation, which commutes with projection. For
\((w,d)\in W\rtimes D\), `act_toral` evaluates the section indexed by \(w\)
at the frame **after** applying \(d\). This section also commutes with
projection. Thus the two inputs to the original toral action agree along
the two composites. `project_action` applies `Lie.pullAction_apply` to the
two universal projections of the changed product to identify the outputs.

## Geometric fibres and scheme points

The original split cover is finite over the curve family. Its map to \(U_0\)
is locally of finite type and quasi-compact by smoothness and quasi-compactness
of the original curve map. These properties pass to the changed family.
For \(t:\operatorname{Spec}K\to U\) with \(K\) algebraically closed,
`fibre_eq` pastes the fibre square with the square of \(p\). This gives an
isomorphism \(e:Y_t\simeq (Y_0)_{r\circ t}\) over \(K\). Checking both
pullback projections proves equivariance.

Given a normalization \(\xi:Z\to (Y_0)_{r\circ t}\) with a lifted action,
`defects_subset` uses \(e^{-1}\circ\xi\) with the same action on \(Z\).
The comparison square with top map \(1_Z\) is cartesian, so
`DefectExtension.ascends` applies over the identity extension \(K/K\).
The fibre is Noetherian, and `DefectExtension.sections_equivariant`
identifies the quotient sections after this scalar extension compatibly
with the actions. `DefectExtension.defect_eq` gives equality of the
invariant dimensions with the dual lattice coefficients. Applying the
inclusion to both \(e\) and \(e^{-1}\) identifies the two sets of values,
hence their infima, including when the sets are empty.

Finally take the canonical geometric point over \(x\in U\). Its composite
with \(r\) lies over \(r(x)\). By `cameralDeltaExtensionInvariant` and
`deltaAtPoint_closedPoint` this composite computes the original defect at
\(r(x)\), even when the two residue fields differ. The geometric equality
therefore gives the claimed equality of `deltaAtPoint`.
