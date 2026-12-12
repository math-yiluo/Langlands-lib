# Division of a Casimir multiplier at a transform zero

`CasimirProfileDivisionStatement` states that if the transform \(H_\alpha\) of a Casimir profile vanishes at \(w\), then \(H_\alpha(z)=(z-w)H_\beta(z)\) for a profile \(\beta\) with the same radius.

This is the analytic division in the Casimir multiplier argument. It follows directly from the integral in `CasimirMultiplier.transform`. On the profile side, multiplication by \(z-w\) corresponds to the differential operator \(D^2-w\). The transform zero supplies the moment conditions for a compactly supported solution, and evenness supplies the first moment condition when \(w=0\).
