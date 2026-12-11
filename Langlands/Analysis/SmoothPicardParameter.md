# Smooth parameter dependence for a Picard solution

Let \(E,P\) be real Banach spaces and \(A\colon E\to\mathcal L(P,E)\)
be smooth. For parameters \(p\) near zero, the equation
\(x'=A(x)p\), \(x(c)=x_0\), admits solutions on a fixed compact time
interval. `IsLocalPicardSolutionFamily` expresses the initial value and
the differential equation on the interior for parameters near zero.
The constructed solution depends smoothly on \(p\) at zero in the
supremum norm. At each time \(t\), its derivative there sends
\(h\) to \((t-c)A(x_0)h\).

The proof uses an inverse function theorem on the product of the
parameter space and the space of continuous curves. Write \(x_*\) for
the constant curve at \(x_0\). The derivative of the primitive of
\((A(x)-A(x_*))p\) at \((0,x_*)\) is zero because both factors vanish
there. The inverse of the resulting residual map solves the Picard
equation. The primitive formula gives the time derivative on the
interior, and the derivative of the inverse gives the parameter formula.
