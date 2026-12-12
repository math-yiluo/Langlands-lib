# Scalar kernel for a wave equation

For \(a\in\mathbb R\), the function `kernel a` solves the equation
\(u''(t)=a\,u(t)\) with \(u(0)=1\) and \(u'(0)=0\). Its definition uses
\(\cosh(t\sqrt a)\cos(t\sqrt{-a})\), with the real square root equal to
zero on negative arguments. Each sign of \(a\) reduces the product to
one factor and gives the two derivative identities. The displacement is even in
time. On \(|t|\le T\) and \(a\le b\), its absolute value is bounded by
\(\cosh(T\sqrt b)\).

For \(s>0\), substitute \(a=b-s^{-1}\) and multiply the displacement
and its derivatives by \(s^2\). The second derivative uses the identity
\(s^2(b-s^{-1})=s(bs-1)\). The resulting displacement, velocity, and
acceleration extend by zero at \(s=0\). The velocity estimate uses the
bound \(\sqrt{s^{-1}+|b|}\le s^{-1}+|b|+1\), so its weighted bound
tends to zero. The displacement bound and the factor \(s(bs-1)\) give
the other two limits. These estimates give joint continuity in time
and the nonnegative resolvent variable.
