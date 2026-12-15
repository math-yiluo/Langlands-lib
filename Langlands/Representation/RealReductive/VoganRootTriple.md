# Restricted root generators for fine compact types

`ParabolicPair.rootTriple` constructs a `VoganRealRootTriple` for every restricted
root of a minimal pair, using the normalization in `Vogan.CompactTypes`. Here the
existence of the triple is independent of whether the restricted root has a real lift.

For a nonzero restricted root vector $X$ put $H=[X,X^\dagger]$. Minimality puts $H$
in the split part. The trace pairing satisfies
$B(H,Z)=\alpha(Z)B(X,X^\dagger)$ for every split vector $Z$. Positivity of the second
factor and nonvanishing of $\alpha$ give $H\ne 0$. Setting $Z=H$ then gives
$\alpha(H)>0$. Rescale $X$ by $r=\sqrt{2/\alpha(H)}$ and $H$ by $r^2$. This normalizes
the coroot value to two while preserving the bracket relation.

The compact generator of each such triple belongs to the derived Lie algebra, since
both root vectors are nonzero-weight vectors and hence brackets up to a scalar. The
generator also commutes with the kernel of the restricted root. Thus for a reduced
root without a real lift the second fineness test forces the generator to act by zero.
Combining this with the real-root test, `IsFineCompactType.generator_spectrum` shows
that every eigenvalue of the action of $i$ times the compact generator belongs to
$\{0,1,-1\}$ for every reduced root.
