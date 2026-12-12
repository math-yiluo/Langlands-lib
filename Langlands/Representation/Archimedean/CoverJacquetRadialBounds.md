# Radial coefficient bounds on a finite central cover

For a finite central cover of a real reductive group, `coverJacquetCoefficient`
evaluates the Hilbert matrix coefficient of two compact-finite smooth vectors
on the lift of the ray \(s\mapsto\exp(-sH_0)\), where \(H_0\) is the
parabolic pair's regular split direction.

The root transport identity and the Cartan involution yield the estimate used
in the proof. Moving a positive-root direction across the coefficient gives
an exponential factor. Moving its adjoint direction back yields compact Lie
derivatives in either argument and a term with the square of that factor.
Solving for the original coefficient gives a bound for \(s\ge s_0>0\).
The positive-root bases extend this estimate to the complex nilradical.

`coverJacquetCoefficient_bound_of_filtration` starts with expansion in finite
bases and uses the nilradical recurrence of the enveloping degree filtration.
The filtration pieces are stable under the compact Lie algebra, so the estimate
bounds coefficients in each piece by the sum of absolute values on the fixed
bases. The constants can depend on the vectors and on \(s_0\).

`coverJacquetCoefficient_rapid_decay` starts with the uniform Hilbert coefficient
bound from unitarity. If the nilradical action spans the module, root transport
improves a simultaneous bound for all vectors by at least the smallest positive
root value at each iteration. This gives bounds at every exponential rate.

The estimates give the radial differential argument for Jacquet nonvanishing
in Wallach, *Real Reductive Groups I*, §§3.7–3.8, in lifted exponential
coordinates. The filtration estimate uses the explicit degree recurrence
from Osborne's finite generation proof.
