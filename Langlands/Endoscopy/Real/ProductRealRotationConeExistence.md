# The alternating origin for a real rotation model

`alternatingPairing` bases the component character of an oriented class at the signs $(-1)^i$ in descending chamber order, numbering the positions from $0$ through $m$. The definition uses the chart of the rotation model, an orthogonal block decomposition and existence of an ordered presentation. It requires no distinguished class or second chart.

## Existence and the cone criterion

`positivePlanes_alternating` counts the positive planes by sending each even position to half its value. This gives $\lfloor m/2\rfloor+1$ planes. By `realEllipticSignature`, twice the positive count in any chart is the positive index, one of $m+1,m+2$. Only one of these is even, so `alternating_signature` identifies the counts. `realEllipticStable.range` then gives a stably related alternating chart.

Use a connected real points model, a compact Cartan with preconnected subgroup, a Cartan positive system, independent frame forms and Haar measure on `R.zeroGroup`. Fix discrete matching data, an oriented exponent and a rotation model with a complex chart $E$. For $m>0$, a square root with the specified conjugation law and smallest weight zero, `inRotationCone_iff_alternating` says a class passes the model differential test exactly when its support signs are alternating. Necessity is `InRotationCone.signs`. For sufficiency, `inRotationCone_iff_signed` reduces the assertion to `alternating_cone` for the strictly decreasing positive weights above zero. Surjectivity of the support signs now supplies a witness, and `unique_inRotationCone` gives uniqueness. By `supportPairingAt_one` this is precisely the trivial row of `alternatingPairing`.

## Ordinary traces

For the trace comparison, retain the model and discrete matching data. Supply a presentation at the unpermuted exponent, a packet projection, a dual centralizer element $y$ and the two restricted trace models. The comparison works for any smallest weight and requires no choice of square root. For a fixed stably related alternating chart and a family of permutations matching the chamber assignments, `alternatingPairing_ordinary_iff_of_chart` characterizes the complex coefficient function on all oriented classes. The weighted character must equal the ambient numerator sign times `ordinarySum` at every strong rotation, rotation invariant and compatible lift. Equivalently the coefficients evaluate the pairing on the image of $y$ under `specialEquiv` and the packet projection.

Indeed `jointSum_eq` expands the joint sum using the chosen permutations. `assignmentFactor_eq_ordinaryFactor` applies term by term because the reference signs are alternating. Substitution gives the claim by `supportPairingAt_iff`. Quantifying over all such charts and permutations gives the same characterization by `stable_alternating_chart` and `exists_matching_permutations`.

These are consequences of the signed orbit construction and rotation trace formulas. The geometric test concerns asymptotic cones. Its identification with the existence of a Whittaker functional requires a separate representation-theoretic argument.
