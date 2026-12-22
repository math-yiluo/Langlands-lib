# A free cyclic action on the split charts

Let \(P\) be `DiagonalPencil` data for \(K/k\) and \(n>0\).
`chart` realizes the two affine pieces of
\[
  z_\sigma^n=x^n+\sigma(a)y^n.
\]
The Boolean `false` sets \(x=1,y=t\) and `true` sets \(y=1,x=t\).
The conditions on the coefficients of `DiagonalChart` follow from
nonvanishing and distinctness of the conjugates of \(a\).
`origin` evaluates at \(t=0\), with all root coordinates equal to one
on the first piece and with the prescribed tuple of roots on the second.

For \(\xi\in\mu_n(K)\), `scale` fixes \(t\) and takes
\(z_\sigma\) to \(\sigma(\xi)z_\sigma\). Taking \(n\)-th powers
shows that this respects the equations. Checking compositions on the
coordinates gives the action `deck` by algebra automorphisms of each
patch.

`deck_free` proves that distinct elements give distinct translates of
any point with values in a nonzero commutative ring. For \(n=1\) the
group is trivial. Otherwise arithmetic Frobenius \(F\) on \(K/k\)
differs from the identity. Indeed, if \(F=1\), the Frobenius condition
at the index \(1\) would give \(z_1=\zeta z_1\) with \(z_1^n=a\ne0\),
contradicting primitivity of \(\zeta\).

If two distinct scalings \(\xi,\eta\) agree at a point, every
\(\sigma(\xi)-\sigma(\eta)\) maps to a unit, so every \(z_\sigma\)
vanishes at that point. In particular the right sides of the equations
at \(F\) and \(1\) both vanish. Their coprimality from `DiagonalChart`
would then imply \(1=0\) in the target ring.
