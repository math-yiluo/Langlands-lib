# Two-sided vanishing for a finite-dimensional linear equation

A scalar solution of \(f'=\lambda f\) satisfies \(f(t)=e^{\lambda(t-s)}f(s)\). If \(\operatorname{Re}\lambda\ge 0\), its norm at a fixed point is bounded by the norms at every later point. If \(\operatorname{Re}\lambda\le 0\), the same comparison holds with earlier points. A solution tending to zero at both ends of the real line is thus zero.

`eq_zero_of_twoSidedLimits_of_finiteDimensional_quotient` applies this argument to a linear family of scalar functions whose differentiation operator descends to a finite-dimensional quotient over \(\mathbb C\). Induction on the generalized eigenspace order reduces each case to the scalar equation. The generalized eigenspaces span the quotient, and the functions vanish on the kernel of the quotient map by assumption.
