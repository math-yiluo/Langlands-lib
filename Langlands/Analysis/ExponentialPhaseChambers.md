# Finite convex chambers for bounded phase differences

`ExponentialPhaseChambersStatement` considers a finite family of continuous
real linear functionals \(L_w\). On the region where \(|L_w(x)|<4\pi\) for
every \(w\), the points where each \(\exp(iL_w(x))\ne 1\) form a union of
finitely many open convex sets.

The proof divides each functional by \(2\pi\). Its value must lie in one
of the open intervals \((k,k+1)\) with \(k=-2,-1,0,1\). This follows by
taking the integer floor and using `Complex.exp_eq_one_iff` to exclude an
integer value. Each chamber is the intersection of the inverse images
of one such interval for each functional. These inverse images are open
by continuity and convex by linearity.
