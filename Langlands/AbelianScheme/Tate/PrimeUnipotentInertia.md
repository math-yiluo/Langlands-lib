# Finite torsion images of square-zero monodromy

`HasSquareZeroMonodromy` requires \((g-1)^2=0\) on the rational Tate module
for every element \(g\) in the acting group. For an abelian scheme at an
algebraically closed point with \(\ell\) invertible, this implies that the
action on \(\ell^n\)-torsion has exponent dividing \(\ell^n\).

The identity \(g(gx-x)=gx-x\) descends to the integral Tate module by
injectivity of the integral-to-rational map. Divisibility of geometric
points gives surjectivity of evaluation onto each finite torsion group.
Equivariance then yields the same identity on \(\ell^n\)-torsion.
Induction gives \(g^k x=x+k(gx-x)\), which becomes \(x\) when
\(k=\ell^n\).

For continuous local inertia in residue characteristic prime to \(\ell\),
the finite image bound supplies the hypothesis of the simultaneous
generation theorem in `PrimeInertiaGenerator`. Its generator has the
same fixed vectors as all of inertia on the rational Tate module.
