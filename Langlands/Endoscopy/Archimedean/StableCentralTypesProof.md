# Proof of the auxiliary compact type comparison

`CompactTransfer.stableCentralTypes` proves `StableCentralTypesStatement`.
The proof passes through ordinary tests on the group carrying the central
extension.

## Descent of the trace

By `centralTests` the averaging map \(P:A\to D\) is a surjective linear
map. Choose a linear right inverse \(i\). If \(t\) is the full group trace,
then \(t\circ i\) is a linear functional on the auxiliary tests. Applying
`centralTrace` to \(iF\) shows it satisfies the quotient trace relation
at every \(F\). Any other such functional coincides with it, since the
two values at \(F\) would be ordinary traces of the same test \(iF\).

## Vanishing at a label

Suppose all ordinary coordinates at \(q(\operatorname{label}(y))\)
vanish on \(f\). `TraceModel.eigen_zero` uses `mem_eigenSpan_iff` to
write each contributing ordinary trace as a finite sum of precisely
such evaluations. Its value is zero. By the trace comparison and
uniqueness, the corresponding quotient trace is zero at \(P f\).
Induction on the linear span gives vanishing of the coordinate \(y\)
on the class of \(P f\).

## One bound for a projected family

`TraceModel.descend` uses the vanishing result to transport an ordinary
spectral cut. For a fixed finite set \(s\) of ordinary labels, the
ordinary type comparison gives a compact bound for realizing families
supported in \(s\). Averaging preserves the bound. Given an arbitrary
class, lift its representative to an ordinary test \(f\), apply the
ordinary cut, and realize that cut by a bounded test \(h\). At a retained
label apply vanishing to \(h-f\), and elsewhere apply it to \(h\).
This proves the projected coordinate formula for \(P h\) with the same
bound for every class.

For a finite bound on coordinate labels take its image under \(q\) as
the cut. A family supported within the original bound is unchanged.
In the other direction, `centralTests` lifts a bounded representative
with its compact types preserved. The ordinary comparison bounds its
spectral support. The inverse image of that support under \(q\) is
finite by the fibre hypothesis, and the vanishing result excludes all
other coordinate labels.
