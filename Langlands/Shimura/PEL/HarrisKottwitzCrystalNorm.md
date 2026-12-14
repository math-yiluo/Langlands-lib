# The period equation and the norm multiplier

Let $N$ denote the ordered norm of the twisted entry $\delta$ over the period $r$. `KottwitzTriple.rotate_norm` proves $\delta\sigma(N)=N\delta$ by induction on the partial products and the period of the coefficient automorphism.

`VirtualDatum.IsVirtualFrame.chooseNormFrame` extracts a `NormFrame` from the virtual comparison for the given twisted entry. The period computation in `virtualLatticeNorm` gives $\Phi^r(x)N=x$. Applied at $xN$, it gives $\Phi^r(xN)=x$. Substitution in the descent equation of the virtual frame identifies right multiplication by $N$ with the pullback of virtual Frobenius on the dual coordinates. The pairing equation is retained after extending the integral dual lift and cancelling the clearing scalar.

`VirtualDatum.NormFrame.multiplier` assumes that pullback by virtual Frobenius scales the rational polarization by $q$. Naturality of the Weil dual lift and contravariance give the corresponding scaling identity for the frame operator. Evaluating with the coordinates shows that simultaneous right multiplication by $N$ scales the Harris form by $q$. Its right adjoint formula also gives scaling by the recorded similitude multiplier. Nondegeneracy supplies a nonzero pairing against the identity, so these scalars agree.
