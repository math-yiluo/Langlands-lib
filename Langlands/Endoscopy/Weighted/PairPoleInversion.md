# Frobenius and inversion on the pole stratum

This is the rank-one coordinate calculation for the distinguished class
in Halleck-Dubé, Lemma 16.21, pp. 159–160. Assume that the toral point
is defined over the inertia fixed field and that the exceptional root
has valuation one. Write $z$ for its oriented value, $q$ for the
base residue cardinality and $x$ for the residue of $zs$ at a simple
pole $s$.

`PoleCoordinates.fixedPoles_step` proves that for some nonzero residue
$a$, independent of $s$, the lower representative of $s$ belongs to
the fixed positions exactly when $x$ is fixed by `residueStep`. This map
sends $x$ to $ax^q$ if the base value of the squared root is a square
and to $(ax^q)^{-1}$ otherwise.

Indeed, `fixedPoles_iff` reduces the condition to arithmetic Frobenius
$\phi$. By `rootUnit_fixed_iff` and `positionFrobenius_fixed_iff` the
square test is equivalent to $\phi(z)=z$. The normalizer acts on the
lower root with parameter $t=c\phi(s)$ for a fixed unit $c$ of valuation
zero. In the square case it preserves the lower root. In the other case
it exchanges the two roots, and the translated representative is
$d(z)u_+(t)$ up to integral factors, with $d$ the coroot.

By `upper_lower` this last representative has the same right integral
coset as $d(zt)u_-(t)$. The binary matrix identity
\[
 d(zt)u_-(t)=u_-((zt)^{-1}z^{-1})d(zt)
\]
holds after passage to the separable closure and hence already over
the inertia fixed field. The last factor is integral since $zt$ has
valuation zero. This proves `upper_opposite`. Finally, the lower
cosets agree exactly when leading residues agree. The transport and
inversion formulas of `PairPoleResidue` give the two stated maps.
