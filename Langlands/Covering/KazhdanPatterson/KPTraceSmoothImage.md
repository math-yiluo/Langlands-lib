# Smooth images at joint finite level

For the automorphic quotient of the Kazhdan–Patterson cover, `TraceSmooth N f`
requires continuity on the quotient, smoothness of the pullback, and a bound
by a constant times the $N$th power of the projected adelic height for every
enveloping derivative. The constant may depend on the derivative.

`exists_traceSmooth` proves that one degree works simultaneously for all
smooth cover tests and all input vectors in the quotient $L^2$, for a fixed
nonzero finite right invariant measure. The subgroup mass estimate gives
the common degree in `quotientCoverSmoothing_growth`. Differentiating the
convolution replaces the kernel by another test function, preserving the
degree. Left invariance descends the continuous convolution to the quotient,
and the pointwise integrated translation theorem identifies it almost
everywhere with the integrated action.

`traceLevelGrowth_of_smoothBounds` reduces the growth condition at joint
finite level to countable square-integrable majorants for smooth representatives
in a label space, at each fixed degree. The archimedean integral stays in
that closed invariant subspace. On a level-fixed input `exists_traceLevelIntegral`
realizes it by an adelic convolution on a scaled vector. Applying the first
result supplies the representative to which the assumed majorants apply.
The height estimate itself does not establish square integrability of the
majorants.
